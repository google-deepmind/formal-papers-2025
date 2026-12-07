module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13927.OffDiagonalK2
public import Papers.arxiv_2504_13927.ConditionalInference

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Classification and Enclosures for the Subsection 4.3 $k = 2$ Table

Formalizes the complete solution structure, certified rational box enclosures, splitting Gibbs
measure (SGM) multiplicity regimes, unconditional $\mu_3$ posterior bounds, and numerical-table
discrepancy for the five $(k = 2, \theta, a)$ parameter rows at the end of Subsection 4.3 (lines
558–585) of F. Herrera, U. A. Rozikov, and M. V. Velasco (`arXiv:2504.13927v2`).
-/

public section

namespace Papers.arxiv_2504_13927

private theorem symmDiagDiff_eq (k : ℕ) (θ a x : ℝ) :
    symmDiagDiff k θ a x = x / a - ((1 + thetaSymm θ * x) / (thetaSymm θ + x)) ^ k :=
  rfl

private theorem channelLikelihood_eq (a b c : ℝ) (s σ : Bool) :
    channelLikelihood a b c s σ =
      match s, σ with
      | false, false => 1
      | false, true => a
      | true, false => b
      | true, true => c :=
  rfl

private theorem edgeCondWeight_eq (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondWeight θ a b c z s₁ s₂ σ₁ σ₂ =
      (if s₁ = s₂ then θ else 1) *
        channelLikelihood a b c s₁ σ₁ * channelLikelihood a b c s₂ σ₂ *
        z s₁ σ₁ * z s₂ σ₂ :=
  rfl

private theorem edgeCondProb_eq (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondProb θ a b c z s₁ s₂ σ₁ σ₂ =
      edgeCondWeight θ a b c z s₁ s₂ σ₁ σ₂ /
        ∑ p : Bool × Bool, edgeCondWeight θ a b c z p.1 p.2 σ₁ σ₂ :=
  rfl

section GeneralK2IntervalHelpers

private lemma continuousOn_fRho (T M α : ℝ) (s : Set ℝ) : ContinuousOn (fRho T M α) s := by
  have h : fRho T M α = fun ρ : ℝ ↦
      M ^ 2 * (α * ρ ^ 3 - 1) ^ 2 - 16 * α * ρ * (1 - ρ ^ 2) ^ 2 := funext (fRho_def T M α)
  rw [h]
  fun_prop

private lemma uFromRho_bounds_lt_one {T α ρ r₁ r₂ uL uU : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hr1 : 0 < r₁) (h1 : r₁ < ρ) (h2 : ρ < r₂) (hr2 : r₂ ≤ 1)
    (hTr1 : 2 < T * r₁) (hαr1 : 1 < α * r₁ ^ 3) (huL : 0 ≤ uL) (huU : 0 ≤ uU)
    (hlo : uL * (4 * (1 - r₁ ^ 2)) ≤ (T * r₁ - 2) * (α * r₁ ^ 3 - 1))
    (hhi : (T * r₂ - 2) * (α * r₂ ^ 3 - 1) ≤ uU * (4 * (1 - r₂ ^ 2))) :
    uL < uFromRho T α ρ ∧ uFromRho T α ρ < uU := by
  have hρ_pos : 0 < ρ := hr1.trans h1
  have hρ_lt1 : ρ < 1 := h2.trans_le hr2
  have hden : 0 < 4 * (1 - ρ ^ 2) := by nlinarith only [hρ_pos, hρ_lt1]
  have hT_lo : 0 < T * r₁ - 2 := sub_pos.mpr hTr1
  have hT_mid : T * r₁ - 2 < T * ρ - 2 := by nlinarith only [hT, h1]
  have hT_hi : T * ρ - 2 < T * r₂ - 2 := by nlinarith only [hT, h2]
  have hp1 : r₁ ^ 3 < ρ ^ 3 := pow_lt_pow_left₀ h1 hr1.le (by norm_num)
  have hp2 : ρ ^ 3 < r₂ ^ 3 := pow_lt_pow_left₀ h2 hρ_pos.le (by norm_num)
  have hα_lo : 0 < α * r₁ ^ 3 - 1 := sub_pos.mpr hαr1
  have hα_mid : α * r₁ ^ 3 - 1 < α * ρ ^ 3 - 1 := by nlinarith only [hα, hp1]
  have hα_hi : α * ρ ^ 3 - 1 < α * r₂ ^ 3 - 1 := by nlinarith only [hα, hp2]
  have hnum_lo : (T * r₁ - 2) * (α * r₁ ^ 3 - 1) < (T * ρ - 2) * (α * ρ ^ 3 - 1) :=
    mul_lt_mul hT_mid hα_mid.le hα_lo (hT_lo.trans hT_mid).le
  have hnum_hi : (T * ρ - 2) * (α * ρ ^ 3 - 1) < (T * r₂ - 2) * (α * r₂ ^ 3 - 1) :=
    mul_lt_mul hT_hi hα_hi.le (hα_lo.trans hα_mid) (hT_lo.trans (hT_mid.trans hT_hi)).le
  have hden_lo : 4 * (1 - ρ ^ 2) < 4 * (1 - r₁ ^ 2) := by nlinarith only [hr1, h1]
  have hden_hi : 4 * (1 - r₂ ^ 2) < 4 * (1 - ρ ^ 2) := by nlinarith only [hρ_pos, h2]
  rw [uFromRho_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hden_lo.le huL).trans hlo) hnum_lo,
    lt_of_lt_of_le hnum_hi (hhi.trans (mul_le_mul_of_nonneg_left hden_hi.le huU))⟩

private lemma uFromRho_bounds_gt_one {T α ρ r₁ r₂ uL uU : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hr1 : 1 ≤ r₁) (h1 : r₁ < ρ) (h2 : ρ < r₂)
    (hTr1 : 2 < T * r₁) (hαr2 : α * r₂ ^ 3 < 1) (huL : 0 ≤ uL) (huU : 0 ≤ uU)
    (hlo : uL * (4 * (r₂ ^ 2 - 1)) ≤ (T * r₁ - 2) * (1 - α * r₂ ^ 3))
    (hhi : (T * r₂ - 2) * (1 - α * r₁ ^ 3) ≤ uU * (4 * (r₁ ^ 2 - 1))) :
    uL < uFromRho T α ρ ∧ uFromRho T α ρ < uU := by
  have hr1_pos : 0 < r₁ := zero_lt_one.trans_le hr1
  have h1ρ : 1 < ρ := hr1.trans_lt h1
  have hden_pos : 0 < 4 * (ρ ^ 2 - 1) := by nlinarith only [h1ρ]
  have hden_neg : 4 * (1 - ρ ^ 2) < 0 := by linarith only [hden_pos]
  have hrew : uFromRho T α ρ = (T * ρ - 2) * (1 - α * ρ ^ 3) / (4 * (ρ ^ 2 - 1)) := by
    rw [uFromRho_def, div_eq_div_iff hden_neg.ne hden_pos.ne']; ring
  have hT_lo : 0 < T * r₁ - 2 := sub_pos.mpr hTr1
  have hT_mid : T * r₁ - 2 < T * ρ - 2 := by nlinarith only [hT, h1]
  have hT_hi : T * ρ - 2 < T * r₂ - 2 := by nlinarith only [hT, h2]
  have hp1 : r₁ ^ 3 < ρ ^ 3 := pow_lt_pow_left₀ h1 hr1_pos.le (by norm_num)
  have hp2 : ρ ^ 3 < r₂ ^ 3 := pow_lt_pow_left₀ h2 (zero_lt_one.trans h1ρ).le (by norm_num)
  have hα_lo : 0 < 1 - α * r₂ ^ 3 := sub_pos.mpr hαr2
  have hα_mid : 1 - α * r₂ ^ 3 < 1 - α * ρ ^ 3 := by nlinarith only [hα, hp2]
  have hα_hi : 1 - α * ρ ^ 3 < 1 - α * r₁ ^ 3 := by nlinarith only [hα, hp1]
  have hnum_lo : (T * r₁ - 2) * (1 - α * r₂ ^ 3) < (T * ρ - 2) * (1 - α * ρ ^ 3) :=
    mul_lt_mul hT_mid hα_mid.le hα_lo (hT_lo.trans hT_mid).le
  have hnum_hi : (T * ρ - 2) * (1 - α * ρ ^ 3) < (T * r₂ - 2) * (1 - α * r₁ ^ 3) :=
    mul_lt_mul hT_hi hα_hi.le (hα_lo.trans hα_mid) (hT_lo.trans (hT_mid.trans hT_hi)).le
  have hden_lo : 4 * (ρ ^ 2 - 1) < 4 * (r₂ ^ 2 - 1) := by nlinarith only [h1ρ, h2]
  have hden_hi : 4 * (r₁ ^ 2 - 1) < 4 * (ρ ^ 2 - 1) := by nlinarith only [hr1, h1]
  rw [hrew, lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]
  exact ⟨lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hden_lo.le huL).trans hlo) hnum_lo,
    lt_of_lt_of_le hnum_hi (hhi.trans (mul_le_mul_of_nonneg_left hden_hi.le huU))⟩

/-- Existence and uniqueness of the off-diagonal root $\rho \in (r_1, r_2)$ of
$f_\rho(T, M, \alpha, \rho) = 0$ on $\{\rho \mid 1 < \rho,\, \alpha \rho^3 < 1\}$ when
$0 < \alpha < 1$. -/
private theorem existsUnique_rho_of_alpha_lt_one {T M α r₁ r₂ : ℝ} (hM : M ≠ 0) (hα0 : 0 < α)
    (hr1 : 1 ≤ r₁) (hr12 : r₁ < r₂) (hr2α : α * r₂ ^ 3 < 1)
    (hf1 : 0 < fRho T M α r₁) (hf2 : fRho T M α r₂ < 0) :
    (∃ ρ : ℝ, r₁ < ρ ∧ ρ < r₂ ∧ 1 < ρ ∧ α * ρ ^ 3 < 1 ∧ fRho T M α ρ = 0) ∧
      (∃! ρ : ℝ, 1 < ρ ∧ α * ρ ^ 3 < 1 ∧ fRho T M α ρ = 0) := by
  obtain ⟨ρ, hρ_icc, hρ_eq⟩ := intermediate_value_Icc' hr12.le (continuousOn_fRho T M α _)
    ⟨hf2.le, hf1.le⟩
  have hρ_gt : r₁ < ρ :=
    lt_of_le_of_ne hρ_icc.1 fun heq ↦ by rw [heq, hρ_eq] at hf1; exact lt_irrefl 0 hf1
  have hρ_lt : ρ < r₂ :=
    lt_of_le_of_ne hρ_icc.2 fun heq ↦ by rw [← heq, hρ_eq] at hf2; exact lt_irrefl 0 hf2
  have h1ρ : 1 < ρ := lt_of_le_of_lt hr1 hρ_gt
  have hαρ : α * ρ ^ 3 < 1 := lt_trans
    (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (n := 3) hρ_lt (by linarith only [h1ρ]) (by norm_num)) hα0)
    hr2α
  refine ⟨⟨ρ, hρ_gt, hρ_lt, h1ρ, hαρ, hρ_eq⟩,
    ⟨ρ, ⟨h1ρ, hαρ, hρ_eq⟩, fun ρ' ⟨h1ρ', hαρ', hρ'_eq⟩ ↦ ?_⟩⟩
  rcases lt_trichotomy ρ ρ' with hlt | heq | hgt
  · linarith only [hρ_eq, hρ'_eq, strictAntiOn_fRho_lt_one (T := T) hM hα0 h1ρ hlt hαρ']
  · exact heq.symm
  · linarith only [hρ_eq, hρ'_eq, strictAntiOn_fRho_lt_one (T := T) hM hα0 h1ρ' hgt hαρ]

/-- Existence and uniqueness of the off-diagonal root $\rho \in (r_1, r_2)$ of
$f_\rho(T, M, \alpha, \rho) = 0$ on $\{\rho \mid 1 < \alpha \rho^3,\, \rho < 1\}$ when
$1 < \alpha$. -/
private theorem existsUnique_rho_of_one_lt_alpha {T M α r₁ r₂ : ℝ} (hM : M ≠ 0) (hα : 1 < α)
    (hr1 : 0 < r₁) (hr12 : r₁ < r₂) (hr2 : r₂ ≤ 1) (hr1α : 1 < α * r₁ ^ 3)
    (hf1 : fRho T M α r₁ < 0) (hf2 : 0 < fRho T M α r₂) :
    (∃ ρ : ℝ, r₁ < ρ ∧ ρ < r₂ ∧ 1 < α * ρ ^ 3 ∧ ρ < 1 ∧ fRho T M α ρ = 0) ∧
      (∃! ρ : ℝ, 1 < α * ρ ^ 3 ∧ ρ < 1 ∧ fRho T M α ρ = 0) := by
  have hα0 : 0 < α := by linarith only [hα]
  obtain ⟨ρ, hρ_icc, hρ_eq⟩ := intermediate_value_Icc hr12.le (continuousOn_fRho T M α _)
    ⟨hf1.le, hf2.le⟩
  have hρ_gt : r₁ < ρ :=
    lt_of_le_of_ne hρ_icc.1 fun heq ↦ by rw [heq, hρ_eq] at hf1; exact lt_irrefl 0 hf1
  have hρ_lt : ρ < r₂ :=
    lt_of_le_of_ne hρ_icc.2 fun heq ↦ by rw [← heq, hρ_eq] at hf2; exact lt_irrefl 0 hf2
  have hαρ : 1 < α * ρ ^ 3 := lt_trans hr1α
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (n := 3) hρ_gt hr1.le (by norm_num)) hα0)
  have hρ1 : ρ < 1 := lt_of_lt_of_le hρ_lt hr2
  refine ⟨⟨ρ, hρ_gt, hρ_lt, hαρ, hρ1, hρ_eq⟩,
    ⟨ρ, ⟨hαρ, hρ1, hρ_eq⟩, fun ρ' ⟨hαρ', hρ'1, hρ'_eq⟩ ↦ ?_⟩⟩
  rcases lt_trichotomy ρ ρ' with hlt | heq | hgt
  · have hmono := strictMonoOn_fRho_div_gt_one (T := T) hM hα hαρ hlt hρ'1
    rw [hρ_eq, hρ'_eq, zero_div, zero_div] at hmono; exact (lt_irrefl 0 hmono).elim
  · exact heq.symm
  · have hmono := strictMonoOn_fRho_div_gt_one (T := T) hM hα hαρ' hgt hρ1
    rw [hρ_eq, hρ'_eq, zero_div, zero_div] at hmono; exact (lt_irrefl 0 hmono).elim

/-- Absence of positive off-diagonal fixed points whenever every valid root $\rho$ satisfies
$u_{\mathrm{from}}(\theta + \theta^{-1}, A^2, \rho) \le 1/2$. -/
private theorem no_offDiag_of_uFromRho_le_half {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hA1 : A ≠ 1)
    (hbound : ∀ ρ : ℝ, 0 < ρ → 2 < (θ + θ⁻¹) * ρ →
      ((A ^ 2 < 1 ∧ 1 < ρ ∧ A ^ 2 * ρ ^ 3 < 1) ∨
        (1 < A ^ 2 ∧ 1 < A ^ 2 * ρ ^ 3 ∧ ρ < 1)) →
      fRho (θ + θ⁻¹) (θ - θ⁻¹) (A ^ 2) ρ = 0 →
      uFromRho (θ + θ⁻¹) (A ^ 2) ρ ≤ 1 / 2) :
    ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → (x ≠ y ∨ z ≠ 1) →
      ¬ IsScaledRootTIFixedPoint θ A x y z := by
  intro x y z hx hy hz hoff h
  obtain ⟨hθ1, hxy, hz1⟩ := h.theta_ne_one_of_offDiag hθ hx hy hz hoff
  obtain ⟨hTr2, _, _, hA_imp, hsigns, hu_gt, _, _, hf, _, _⟩ :=
    h.offDiag_reduction hθ hθ1 hA hx hy hz hxy hz1
  set ρ := (x + y) / (A * (1 + z))
  have hρ : 0 < ρ := by positivity
  have hTr2' : 2 < (θ + θ⁻¹) * ρ := by
    have hT : 0 < θ + θ⁻¹ := by positivity
    rw [div_lt_iff₀ hT, mul_comm] at hTr2; exact hTr2
  have hα_ne : A ^ 2 ≠ 1 := fun heq ↦ hA1 (by nlinarith only [hA, heq])
  have hdom : (A ^ 2 < 1 ∧ 1 < ρ ∧ A ^ 2 * ρ ^ 3 < 1) ∨
      (1 < A ^ 2 ∧ 1 < A ^ 2 * ρ ^ 3 ∧ ρ < 1) := by
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · exact Or.inl ⟨hlt, (hsigns.1 hlt).1, (hsigns.1 hlt).2⟩
    · exact Or.inr ⟨hgt, (hsigns.2.1 hgt).2, (hsigns.2.1 hgt).1⟩
  have hu_le := hbound ρ hρ hTr2' hdom hf
  rw [← (hA_imp hA1).2] at hu_le
  linarith only [hu_gt, hu_le]

/-- Construction of the involution pair $(x_1, y_1, z_1)$ ($0 < z_1 < 1$) and
$(y_1 / z_1, x_1 / z_1, z_1^{-1})$ ($1 < z_1^{-1}$) of distinct positive off-diagonal solutions
with certified rational $z$-bounds from an enclosed root $\rho \in (r_1, r_2)$. -/
private theorem exists_offDiag_pair_of_bounds {θ A ρ r₁ uL uU zL zU : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hA : 0 < A) (_hA1 : A ≠ 1)
    (hr1 : 0 < r₁) (hρ1 : r₁ < ρ) (hρ_ne1 : ρ ≠ 1)
    (hTr1 : 2 < (θ + θ⁻¹) * r₁) (hf : fRho (θ + θ⁻¹) (θ - θ⁻¹) (A ^ 2) ρ = 0)
    (huL : 1 / 2 ≤ uL) (hu_lo : uL < uFromRho (θ + θ⁻¹) (A ^ 2) ρ)
    (hu_hi : uFromRho (θ + θ⁻¹) (A ^ 2) ρ < uU) (huU : uU < 1)
    (h2u : 2 * uU - 1 ≤ A ^ 2 * r₁ ^ 3)
    (hzL : 0 < zL) (hzLU : zL ≤ zU) (hzU : zU < 1)
    (hz_lo : 2 * uU / (1 - uU) ≤ zL + zL⁻¹) (hz_hi : zU + zU⁻¹ ≤ 2 * uL / (1 - uL)) :
    ∃ x₁ y₁ z₁ : ℝ,
      0 < x₁ ∧ 0 < y₁ ∧ 0 < z₁ ∧ z₁ < 1 ∧ x₁ ≠ y₁ ∧
      IsScaledRootTIFixedPoint θ A x₁ y₁ z₁ ∧
      0 < y₁ / z₁ ∧ 0 < x₁ / z₁ ∧ 1 < z₁⁻¹ ∧ y₁ / z₁ ≠ x₁ / z₁ ∧
      IsScaledRootTIFixedPoint θ A (y₁ / z₁) (x₁ / z₁) z₁⁻¹ ∧
      (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      zL ≤ z₁ ∧ z₁ ≤ zU ∧ zL ^ 2 ≤ z₁ ^ 2 ∧ z₁ ^ 2 ≤ zU ^ 2 ∧
      x₁ + y₁ = A * ρ * (1 + z₁) ∧
      x₁ - y₁ = A * ((θ + θ⁻¹) * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) /
        ((θ - θ⁻¹) * (1 + z₁ ^ 2)) := by
  set u := uFromRho (θ + θ⁻¹) (A ^ 2) ρ
  have hu_gt : 1 / 2 < u := lt_of_le_of_lt huL hu_lo
  have hu_lt : u < 1 := lt_trans hu_hi huU
  have hT_pos : 0 < θ + θ⁻¹ := by positivity
  have hTr2 : 2 < (θ + θ⁻¹) * ρ := lt_trans hTr1 (mul_lt_mul_of_pos_left hρ1 hT_pos)
  have h2u_lt : 2 * u - 1 < A ^ 2 * ρ ^ 3 := lt_of_lt_of_le (by linarith only [hu_hi])
    (h2u.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr1.le hρ1.le 3) (sq_nonneg A)))
  set ζ := 2 * u / (1 - u)
  set z₁ := (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2
  set z₂ := (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2
  have hz₁_pos : 0 < z₁ := (uStar_eq_iff hu_gt hu_lt zero_lt_one).2.1
  obtain ⟨hu_iff, _, hz₁_lt1, _, hz_prod⟩ := uStar_eq_iff hu_gt hu_lt hz₁_pos
  change z₁ < 1 at hz₁_lt1
  have huz₁ : uStar z₁ = u := hu_iff.mpr (Or.inl rfl)
  set x₁ := (A * ρ * (1 + z₁) +
    A * ((θ + θ⁻¹) * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) / ((θ - θ⁻¹) * (1 + z₁ ^ 2))) / 2
  set y₁ := (A * ρ * (1 + z₁) -
    A * ((θ + θ⁻¹) * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) / ((θ - θ⁻¹) * (1 + z₁ ^ 2))) / 2
  obtain ⟨hx₁, hy₁, hxy₁, hfix₁, hρ_eq⟩ := offDiag_k2_reconstruct hθ hθ1 hA (hr1.trans hρ1) hρ_ne1
    hTr2 hf h2u_lt hz₁_pos hz₁_lt1.ne huz₁
  obtain ⟨hy₁', hx₁', hz₁', hfix₂⟩ := hfix₁.involution hθ hx₁ hy₁ hz₁_pos
  have hz₁_inv_gt1 : 1 < z₁⁻¹ := (one_lt_inv₀ hz₁_pos).mpr hz₁_lt1
  have hyx_ne : y₁ / z₁ ≠ x₁ / z₁ := fun h ↦ hxy₁ ((div_left_inj₀ hz₁_pos.ne').mp h).symm
  have hne12 : (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) := fun h ↦ by
    have hz_eq := congrArg (fun p ↦ p.2.2) h
    dsimp only at hz_eq; rw [← hz_eq] at hz₁_inv_gt1; linarith only [hz₁_lt1, hz₁_inv_gt1]
  have hζ_sum : z₁ + z₁⁻¹ = ζ := by
    have hz2_eq : z₂ = z₁⁻¹ := eq_inv_of_mul_eq_one_right hz_prod
    dsimp [z₁, z₂] at hz2_eq ⊢; linarith only [hz2_eq]
  have h1u : 0 < 1 - u := by linarith only [hu_lt]
  have h1uL : 0 < 1 - uL := by linarith only [huL, hu_lo, hu_lt]
  have h1uU : 0 < 1 - uU := by linarith only [huU]
  have hζ_lo : 2 * uL / (1 - uL) ≤ ζ := by
    dsimp [ζ]; rw [div_le_div_iff₀ h1uL h1u]; nlinarith only [hu_lo]
  have hζ_hi : ζ ≤ 2 * uU / (1 - uU) := by
    dsimp [ζ]; rw [div_le_div_iff₀ h1u h1uU]; nlinarith only [hu_hi]
  have hz_rel : ∀ {w : ℝ}, 0 < w → w < 1 →
      (z₁ - w) * (1 - z₁ * w) = -(z₁ * w * (ζ - (w + w⁻¹))) ∧ 0 < 1 - z₁ * w := by
    intro w hw0 hw1
    refine ⟨by rw [← hζ_sum]; field_simp [hz₁_pos.ne', hw0.ne']; ring, ?_⟩
    have : z₁ * w < 1 := (mul_lt_mul_of_pos_right hz₁_lt1 hw0).trans (by linarith only [hw1])
    linarith only [this]
  have hzU_pos : 0 < zU := hzL.trans_le hzLU
  have hzL_le : zL ≤ z₁ := by
    obtain ⟨hfac, h1zz⟩ := hz_rel hzL (hzLU.trans_lt hzU)
    have hprod : 0 ≤ (z₁ - zL) * (1 - z₁ * zL) := by
      rw [hfac]; nlinarith only [mul_pos hz₁_pos hzL, hζ_hi, hz_lo]
    nlinarith only [h1zz, hprod]
  have hzU_le : z₁ ≤ zU := by
    obtain ⟨hfac, h1zz⟩ := hz_rel hzU_pos hzU
    have hprod : (z₁ - zU) * (1 - z₁ * zU) ≤ 0 := by
      rw [hfac]; nlinarith only [mul_pos hz₁_pos hzU_pos, hz_hi, hζ_lo]
    nlinarith only [h1zz, hprod]
  obtain ⟨_, _, _, _, _, _, _, _, _, hxy_sum, hxy_diff⟩ :=
    hfix₁.offDiag_reduction hθ hθ1 hA hx₁ hy₁ hz₁_pos hxy₁ hz₁_lt1.ne
  rw [hρ_eq] at hxy_sum hxy_diff
  exact ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁_pos, hz₁_lt1, hxy₁, hfix₁, hy₁', hx₁', hz₁_inv_gt1, hyx_ne,
    hfix₂, hne12, hzL_le, hzU_le, by nlinarith only [hzL, hzL_le], by nlinarith only [hz₁_pos,
      hzU_le],
    hxy_sum, hxy_diff⟩

/-- Certified rational box bounds for $(x_1, y_1)$ and $(y_1 / z_1, x_1 / z_1, z_1^{-1})$ when
$M = \theta - \theta^{-1} < 0$ ($0 < \theta < 1$). -/
private theorem offDiag_xy_box_of_negM {T M A ρ x₁ y₁ z₁ AL AU r₁ r₂ zL zU : ℝ}
    (hM_neg : M < 0) (hAL : 0 < AL) (hAL_le : AL ≤ A) (hAU_le : A ≤ AU)
    (hr1 : 0 < r₁) (hr1_le : r₁ ≤ ρ) (hr2_le : ρ ≤ r₂) (hTr1 : 2 < T * r₁)
    (hzL : 0 < zL) (hzL_le : zL ≤ z₁) (hzU_le : z₁ ≤ zU) (hzU : zU < 1)
    (hsum : x₁ + y₁ = A * ρ * (1 + z₁))
    (hdiff : x₁ - y₁ = A * (T * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) / (M * (1 + z₁ ^ 2))) :
    let SL := AL * r₁ * (1 + zL); let SU := AU * r₂ * (1 + zU)
    let dL := AL * (T * r₁ - 2) * (1 + zL) * (1 - zU ^ 2) / ((-M) * (1 + zU ^ 2))
    let dU := AU * (T * r₂ - 2) * (1 + zU) * (1 - zL ^ 2) / ((-M) * (1 + zL ^ 2))
    (SL - dU) / 2 ≤ x₁ ∧ x₁ ≤ (SU - dL) / 2 ∧
      (SL + dL) / 2 ≤ y₁ ∧ y₁ ≤ (SU + dU) / 2 := by
  dsimp only
  have hA : 0 < A := hAL.trans_le hAL_le
  have hAU : 0 < AU := hA.trans_le hAU_le
  have hρ : 0 < ρ := hr1.trans_le hr1_le
  have hr2 : 0 < r₂ := hρ.trans_le hr2_le
  have hz₁ : 0 < z₁ := hzL.trans_le hzL_le
  have hzU_pos : 0 < zU := hz₁.trans_le hzU_le
  have hT_pos : 0 < T := pos_of_mul_pos_left (by linarith only [hTr1] : 0 < T * r₁) hr1.le
  have hTr_ρ : 0 < T * ρ - 2 := by nlinarith only [hT_pos, hTr1, hr1_le]
  have h1zU : 0 < 1 - zU ^ 2 := by nlinarith only [hzU_pos, hzU]
  have h1z1 : 0 < 1 - z₁ ^ 2 := by nlinarith only [hz₁, hzU_le, hzU]
  have hSL : AL * r₁ * (1 + zL) ≤ x₁ + y₁ := by
    rw [hsum]; have h1 : AL * r₁ ≤ A * ρ := mul_le_mul hAL_le hr1_le hr1.le hA.le
    exact mul_le_mul h1 (by linarith only [hzL_le]) (by positivity) (by positivity)
  have hSU : x₁ + y₁ ≤ AU * r₂ * (1 + zU) := by
    rw [hsum]; have h1 : A * ρ ≤ AU * r₂ := mul_le_mul hAU_le hr2_le hρ.le hAU.le
    exact mul_le_mul h1 (by linarith only [hzU_le]) (by positivity) (by positivity)
  have hneg_diff : y₁ - x₁ = A * (T * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) / ((-M) * (1 + z₁ ^ 2)) := by
    have hM_ne : M ≠ 0 := hM_neg.ne
    have hD_ne : 1 + z₁ ^ 2 ≠ 0 := by positivity
    rw [show y₁ - x₁ = -(x₁ - y₁) by ring, hdiff]; field_simp [hM_ne, hD_ne]
  have mul4_le : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ},
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → 0 ≤ c₁ → c₁ ≤ c₂ → 0 ≤ d₁ → d₁ ≤ d₂ →
      a₁ * b₁ * c₁ * d₁ ≤ a₂ * b₂ * c₂ * d₂ := fun ha₀ ha hb₀ hb hc₀ hc hd₀ hd ↦
    mul_le_mul (mul_le_mul (mul_le_mul ha hb hb₀ (ha₀.trans ha)) hc hc₀
      (mul_nonneg (ha₀.trans ha) (hb₀.trans hb))) hd hd₀
      (mul_nonneg (mul_nonneg (ha₀.trans ha) (hb₀.trans hb)) (hc₀.trans hc))
  have hTr2_pos : 0 < T * r₂ - 2 := by nlinarith only [hT_pos, hTr_ρ, hr2_le]
  have h1zL : 0 < 1 - zL ^ 2 := by nlinarith only [hzL, hzL_le, hz₁, hzU_le, hzU]
  have hnumL : AL * (T * r₁ - 2) * (1 + zL) * (1 - zU ^ 2) ≤
      A * (T * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) :=
    mul4_le hAL.le hAL_le (by linarith only [hTr1]) (by nlinarith only [hT_pos, hr1_le])
      (by positivity) (by linarith only [hzL_le]) h1zU.le (by nlinarith only [hz₁, hzU_le])
  have hnumU : A * (T * ρ - 2) * (1 + z₁) * (1 - z₁ ^ 2) ≤
      AU * (T * r₂ - 2) * (1 + zU) * (1 - zL ^ 2) :=
    mul4_le hA.le hAU_le hTr_ρ.le (by nlinarith only [hT_pos, hr2_le])
      (by positivity) (by linarith only [hzU_le]) h1z1.le (by nlinarith only [hzL, hzL_le])
  have hdL : AL * (T * r₁ - 2) * (1 + zL) * (1 - zU ^ 2) / ((-M) * (1 + zU ^ 2)) ≤ y₁ - x₁ := by
    rw [hneg_diff]
    exact div_le_div₀ (by positivity) hnumL
      (mul_pos (by linarith only [hM_neg]) (by positivity))
      (mul_le_mul_of_nonneg_left (by nlinarith only [hz₁, hzU_le]) (by linarith only [hM_neg]))
  have hdU : y₁ - x₁ ≤ AU * (T * r₂ - 2) * (1 + zU) * (1 - zL ^ 2) / ((-M) * (1 + zL ^ 2)) := by
    rw [hneg_diff]
    exact div_le_div₀ (by positivity) hnumU
      (mul_pos (by linarith only [hM_neg]) (by positivity))
      (mul_le_mul_of_nonneg_left (by nlinarith only [hzL, hzL_le]) (by linarith only [hM_neg]))
  exact ⟨by linarith only [hSL, hdU], by linarith only [hSU, hdL],
    by linarith only [hSL, hdL], by linarith only [hSU, hdU]⟩

/-- Unique positive symmetric-diagonal solution $(u_0, u_0, 1)$ of `IsTIFixedPoint 2 θ a a 1`
with certified rational enclosure $(u_L,
  u_U)$ via `symmDiagDiff` and `strictMonoOn_symmDiagDiff`. -/
private theorem existsUnique_ti_diag_sol_box {θ a uL uU : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (huL : 0 < uL) (huU : 0 < uU)
    (hgL : symmDiagDiff 2 θ a uL < 0) (hgU : 0 < symmDiagDiff 2 θ a uU) :
    ∃ u₀ : ℝ, uL < u₀ ∧ u₀ < uU ∧ IsTIFixedPoint 2 θ a a 1 u₀ u₀ 1 ∧
      ∀ u : ℝ, 0 < u → IsTIFixedPoint 2 θ a a 1 u u 1 → u = u₀ := by
  obtain ⟨u₀, ⟨hu₀, hfix₀⟩, huniq⟩ := existsUnique_ti_diag_sol (k := 2) (by omega) hθ ha
  have hD := tiDenom_pos hθ hu₀ hu₀ zero_lt_one
  have hrat : (θ + u₀ + u₀ + θ⁻¹ * 1) / tiDenom θ u₀ u₀ 1 =
      (1 + thetaSymm θ * u₀) / (thetaSymm θ + u₀) := by
    rw [div_eq_div_iff hD.ne' (add_pos (thetaSymm_pos hθ) hu₀).ne',
      tiDenom_def, thetaSymm_def]; field_simp [(by positivity : 0 < θ + θ⁻¹).ne']; ring
  have hg0 : symmDiagDiff 2 θ a u₀ = 0 := by
    rw [symmDiagDiff_eq, sub_eq_zero, div_eq_iff ha.ne', mul_comm _ a, ← hrat]
    exact hfix₀.1
  have hmono := strictMonoOn_symmDiagDiff 2 hθ ha
  have huL_lt : uL < u₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith only [hgL, hg0]
    · linarith only [hgL, hg0, hmono hu₀ huL hgt]
  have huU_gt : u₀ < uU := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith only [hgU, hg0]
    · linarith only [hgU, hg0, hmono huU hu₀ hgt]
  exact ⟨u₀, huL_lt, huU_gt, hfix₀, fun u hu hfix ↦ huniq u ⟨hu, hfix⟩⟩

/-- Unique positive symmetric-diagonal solution $(x_0, x_0, 1)$ of `IsScaledRootTIFixedPoint θ A`
with certified rational enclosure $(x_L,
  x_U)$ via `symmDiagDiff` and `strictMonoOn_symmDiagDiff`. -/
private theorem existsUnique_scaled_diag_sol_box {θ A xL xU : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hxL : 0 < xL) (hxU : 0 < xU)
    (hgL : symmDiagDiff 2 θ (A ^ 2) (xL ^ 2) < 0)
    (hgU : 0 < symmDiagDiff 2 θ (A ^ 2) (xU ^ 2)) :
    ∃ x₀ : ℝ, xL < x₀ ∧ x₀ < xU ∧ IsScaledRootTIFixedPoint θ A x₀ x₀ 1 ∧
      ∀ x : ℝ, 0 < x → IsScaledRootTIFixedPoint θ A x x 1 → x = x₀ := by
  obtain ⟨u₀, huL, huU, hfix_u, huniq_u⟩ := existsUnique_ti_diag_sol_box hθ (sq_pos_of_pos hA)
    (sq_pos_of_pos hxL) (sq_pos_of_pos hxU) hgL hgU
  have hu₀ : 0 < u₀ := (sq_pos_of_pos hxL).trans huL
  set x₀ := Real.sqrt u₀
  have hx₀ : 0 < x₀ := Real.sqrt_pos.mpr hu₀
  have hx₀_sq : x₀ ^ 2 = u₀ := Real.sq_sqrt hu₀.le
  have hfix_x : IsScaledRootTIFixedPoint θ A x₀ x₀ 1 := by
    rw [← isRootTIFixedPoint_k2_iff_scaled,
      isRootTIFixedPoint_iff_isTIFixedPoint (k := 2) (by omega) hθ hA hx₀ hx₀ zero_lt_one,
      hx₀_sq, one_pow]
    exact hfix_u
  refine ⟨x₀, by nlinarith only [hxL, hx₀, hx₀_sq, huL], by nlinarith only [hxU, hx₀, hx₀_sq, huU],
    hfix_x, fun x hx hfix ↦ ?_⟩
  have hsq_eq : x ^ 2 = u₀ := huniq_u (x ^ 2) (sq_pos_of_pos hx) (by
    simpa [one_pow] using
      (isRootTIFixedPoint_iff_isTIFixedPoint (k := 2) (by omega) hθ hA hx hx zero_lt_one).mp hfix)
  nlinarith only [hx, hx₀, hx₀_sq, hsq_eq]

private lemma three_sols_ncard_classification {P : ℝ → ℝ → ℝ → Prop} {t₀ t₁ t₂ : ℝ × ℝ × ℝ}
    (ht₀ : 0 < t₀.1 ∧ 0 < t₀.2.1 ∧ 0 < t₀.2.2)
    (ht₁ : 0 < t₁.1 ∧ 0 < t₁.2.1 ∧ 0 < t₁.2.2)
    (ht₂ : 0 < t₂.1 ∧ 0 < t₂.2.1 ∧ 0 < t₂.2.2)
    (hne01 : t₀ ≠ t₁) (hne02 : t₀ ≠ t₂) (hne12 : t₁ ≠ t₂)
    (hdiag0 : t₀.1 = t₀.2.1 ∧ t₀.2.2 = 1)
    (hoff1 : t₁.1 ≠ t₁.2.1 ∨ t₁.2.2 ≠ 1) (hoff2 : t₂.1 ≠ t₂.2.1 ∨ t₂.2.2 ≠ 1)
    (hiff : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      (P a b c ↔ (a, b, c) = t₀ ∨ (a, b, c) = t₁ ∨ (a, b, c) = t₂)) :
    ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ P t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        P t.1 t.2.1 t.2.2}).ncard = 2 := by
  have hiff' : ∀ t : ℝ × ℝ × ℝ, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ P t.1 t.2.1 t.2.2 ↔
      t = t₀ ∨ t = t₁ ∨ t = t₂ := by
    rintro ⟨a, b, c⟩
    refine ⟨fun ⟨ha, hb, hc, hp⟩ ↦ (hiff a b c ha hb hc).mp hp, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨ht₀.1, ht₀.2.1, ht₀.2.2, (hiff _ _ _ ht₀.1 ht₀.2.1 ht₀.2.2).mpr (Or.inl rfl)⟩
    · exact ⟨ht₁.1, ht₁.2.1, ht₁.2.2,
        (hiff _ _ _ ht₁.1 ht₁.2.1 ht₁.2.2).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨ht₂.1, ht₂.2.1, ht₂.2.2,
        (hiff _ _ _ ht₂.1 ht₂.2.1 ht₂.2.2).mpr (Or.inr (Or.inr rfl))⟩
  have hall : {t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ P t.1 t.2.1 t.2.2} =
      {t₀, t₁, t₂} := by ext t; exact (hiff' t).trans (by simp)
  have hoff : {t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
      P t.1 t.2.1 t.2.2} = {t₁, t₂} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3, hd, hp⟩
      rcases (hiff' t).mp ⟨h1, h2, h3, hp⟩ with rfl | rfl | rfl
      · exact (hd.elim (fun h ↦ h hdiag0.1) (fun h ↦ h hdiag0.2)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · obtain ⟨h1, h2, h3, hp⟩ := (hiff' _).mpr (Or.inr (Or.inl rfl))
        exact ⟨h1, h2, h3, hoff1, hp⟩
      · obtain ⟨h1, h2, h3, hp⟩ := (hiff' _).mpr (Or.inr (Or.inr rfl))
        exact ⟨h1, h2, h3, hoff2, hp⟩
  have hnc3 : ({t₀, t₁, t₂} : Set (ℝ × ℝ × ℝ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]), Set.ncard_pair hne12]
  exact ⟨hall ▸ hnc3, hoff ▸ Set.ncard_pair hne12⟩

private lemma unique_sol_ncard_classification {P : ℝ → ℝ → ℝ → Prop} {t₀ : ℝ × ℝ × ℝ}
    (ht₀ : 0 < t₀.1 ∧ 0 < t₀.2.1 ∧ 0 < t₀.2.2) (hdiag0 : t₀.1 = t₀.2.1 ∧ t₀.2.2 = 1)
    (hiff : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (P a b c ↔ (a, b, c) = t₀)) :
    ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ P t.1 t.2.1 t.2.2}).ncard = 1 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        P t.1 t.2.1 t.2.2}).ncard = 0 := by
  have hiff' : ∀ t : ℝ × ℝ × ℝ, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ P t.1 t.2.1 t.2.2 ↔ t = t₀ := by
    rintro ⟨a, b, c⟩
    exact ⟨fun ⟨ha, hb, hc, hp⟩ ↦ (hiff a b c ha hb hc).mp hp,
      fun h ↦ by rw [h]; exact ⟨ht₀.1, ht₀.2.1, ht₀.2.2,
        (hiff _ _ _ ht₀.1 ht₀.2.1 ht₀.2.2).mpr rfl⟩⟩
  have hall : {t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ P t.1 t.2.1 t.2.2} = {t₀} := by
    ext t; exact (hiff' t).trans (by simp)
  have hoff : {t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
      P t.1 t.2.1 t.2.2} = ∅ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2 h3 hd hp
    obtain rfl := (hiff' t).mp ⟨h1, h2, h3, hp⟩
    exact hd.elim (fun h ↦ h hdiag0.1) (fun h ↦ h hdiag0.2)
  exact ⟨hall ▸ Set.ncard_singleton t₀, hoff ▸ Set.ncard_empty _⟩

private lemma scaled_to_ti_three_sols {θ a x₀ x₁ y₁ z₁ : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hz₁ : 0 < z₁)
    (hne01 : (x₀, x₀, 1) ≠ (x₁, y₁, z₁))
    (hne02 : (x₀, x₀, 1) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹))
    (hne12 : (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹))
    (hiff : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (IsScaledRootTIFixedPoint θ (Real.sqrt a) x y z ↔
        (x, y, z) = (x₀, x₀, 1) ∨ (x, y, z) = (x₁, y₁, z₁) ∨
          (x, y, z) = (y₁ / z₁, x₁ / z₁, z₁⁻¹))) :
    let u₀ := x₀ ^ 2; let u₁ := x₁ ^ 2; let v₁ := y₁ ^ 2; let w₁ := z₁ ^ 2
    0 < u₀ ∧ 0 < u₁ ∧ 0 < v₁ ∧ 0 < w₁ ∧
      (u₀, u₀, 1) ≠ (u₁, v₁, w₁) ∧ (u₀, u₀, 1) ≠ (v₁ / w₁, u₁ / w₁, w₁⁻¹) ∧
      (u₁, v₁, w₁) ≠ (v₁ / w₁, u₁ / w₁, w₁⁻¹) ∧
      ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        (IsTIFixedPoint 2 θ a a 1 u v w ↔
          (u, v, w) = (u₀, u₀, 1) ∨ (u, v, w) = (u₁, v₁, w₁) ∨
            (u, v, w) = (v₁ / w₁, u₁ / w₁, w₁⁻¹)) := by
  dsimp only
  have sq_inj : ∀ {p q : ℝ}, 0 < p → 0 < q → p ^ 2 = q ^ 2 → p = q := fun hp hq h ↦ by
    nlinarith only [hp, hq, h]
  have hne01' : (x₀ ^ 2, x₀ ^ 2, (1 : ℝ)) ≠ (x₁ ^ 2, y₁ ^ 2, z₁ ^ 2) := fun h ↦ hne01 (by
    have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p ↦ p.2.1) h
    have h3 := congrArg (fun p ↦ p.2.2) h; dsimp only at h1 h2 h3
    exact Prod.ext (sq_inj hx₀ hx₁ h1) (Prod.ext (sq_inj hx₀ hy₁ h2)
      (sq_inj zero_lt_one hz₁ (by linarith only [h3]))))
  have hne02' : (x₀ ^ 2, x₀ ^ 2, (1 : ℝ)) ≠ (y₁ ^ 2 / z₁ ^ 2, x₁ ^ 2 / z₁ ^ 2, (z₁ ^ 2)⁻¹) :=
    fun h ↦ hne02 (by
      have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p ↦ p.2.1) h
      have h3 := congrArg (fun p ↦ p.2.2) h; dsimp only at h1 h2 h3
      rw [← div_pow] at h1 h2; rw [← inv_pow] at h3
      exact Prod.ext (sq_inj hx₀ (div_pos hy₁ hz₁) h1) (Prod.ext (sq_inj hx₀ (div_pos hx₁ hz₁) h2)
        (sq_inj zero_lt_one (inv_pos.mpr hz₁) (by linarith only [h3]))))
  have hne12' : (x₁ ^ 2, y₁ ^ 2, z₁ ^ 2) ≠ (y₁ ^ 2 / z₁ ^ 2, x₁ ^ 2 / z₁ ^ 2, (z₁ ^ 2)⁻¹) :=
    fun h ↦ hne12 (by
      have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p ↦ p.2.1) h
      have h3 := congrArg (fun p ↦ p.2.2) h; dsimp only at h1 h2 h3
      rw [← div_pow] at h1 h2; rw [← inv_pow] at h3
      exact Prod.ext (sq_inj hx₁ (div_pos hy₁ hz₁) h1) (Prod.ext (sq_inj hy₁ (div_pos hx₁ hz₁) h2)
        (sq_inj hz₁ (inv_pos.mpr hz₁) h3)))
  refine ⟨sq_pos_of_pos hx₀, sq_pos_of_pos hx₁, sq_pos_of_pos hy₁, sq_pos_of_pos hz₁,
    hne01', hne02', hne12', fun u v w hu hv hw ↦ ?_⟩
  rw [isTIFixedPoint_k2_iff_scaled hθ ha hu hv hw,
    hiff _ _ _ (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hw)]
  have sq_eq_iff : ∀ {s t : ℝ}, 0 < s → 0 < t → (Real.sqrt s = t ↔ s = t ^ 2) :=
    fun hs ht ↦ ⟨fun h ↦ by rw [← h, Real.sq_sqrt hs.le],
      fun h ↦ by rw [h, Real.sqrt_sq ht.le]⟩
  simp only [Prod.mk.injEq, sq_eq_iff hu hx₀, sq_eq_iff hv hx₀, sq_eq_iff hw zero_lt_one, one_pow,
    sq_eq_iff hu hx₁, sq_eq_iff hv hy₁, sq_eq_iff hw hz₁,
    sq_eq_iff hu (div_pos hy₁ hz₁), sq_eq_iff hv (div_pos hx₁ hz₁),
    sq_eq_iff hw (inv_pos.mpr hz₁), div_pow, inv_pow]

private lemma scaled_classification_of_pair {θ A x₀ x₁ y₁ z₁ : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hx₀ : 0 < x₀) (hfix₀ : IsScaledRootTIFixedPoint θ A x₀ x₀ 1)
    (huniq₀ : ∀ x : ℝ, 0 < x → IsScaledRootTIFixedPoint θ A x x 1 → x = x₀)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hz₁ : 0 < z₁) (hz₁_lt1 : z₁ < 1) (hxy₁ : x₁ ≠ y₁)
    (hfix₁ : IsScaledRootTIFixedPoint θ A x₁ y₁ z₁)
    (hy₁' : 0 < y₁ / z₁) (hx₁' : 0 < x₁ / z₁) (hz₁_inv : 1 < z₁⁻¹) (hyx_ne : y₁ / z₁ ≠ x₁ / z₁)
    (hfix₂ : IsScaledRootTIFixedPoint θ A (y₁ / z₁) (x₁ / z₁) z₁⁻¹)
    (hne12 : (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹)) :
    (x₀, x₀, 1) ≠ (x₁, y₁, z₁) ∧ (x₀, x₀, 1) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (IsScaledRootTIFixedPoint θ A x y z ↔
          (x, y, z) = (x₀, x₀, 1) ∨ (x, y, z) = (x₁, y₁, z₁) ∨
            (x, y, z) = (y₁ / z₁, x₁ / z₁, z₁⁻¹))) := by
  have hne01 : (x₀, x₀, (1 : ℝ)) ≠ (x₁, y₁, z₁) := fun h ↦ by
    have hz := congrArg (fun p ↦ p.2.2) h; dsimp only at hz; linarith only [hz₁_lt1, hz]
  have hne02 : (x₀, x₀, (1 : ℝ)) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) := fun h ↦ by
    have hz := congrArg (fun p ↦ p.2.2) h; dsimp only at hz; linarith only [hz₁_inv, hz]
  refine ⟨hne01, hne02, hne12, fun x y z hx hy hz ↦ ⟨fun hfix ↦ ?_, fun hmem ↦ ?_⟩⟩
  · by_cases hdiag : x = y ∧ z = 1
    · rcases hdiag with ⟨rfl, rfl⟩
      exact Or.inl (by rw [huniq₀ x hx hfix])
    · obtain ⟨_, ta, tb, htwo⟩ := fRho_unique_offDiag hθ hA
      have h1 := htwo hx₁ hy₁ hz₁ (Or.inl hxy₁) hfix₁
      have h2 := htwo hy₁' hx₁' (inv_pos.mpr hz₁) (Or.inl hyx_ne) hfix₂
      have hcur := htwo hx hy hz (by tauto) hfix
      rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
      · exact (hne12 heq.symm).elim
      · exact hcur.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (h.trans heq.symm)))
      · exact hcur.elim (fun h ↦ Or.inr (Or.inr (h.trans heq.symm))) (fun h ↦ Or.inr (Or.inl h))
      · exact (hne12 heq.symm).elim
  · rcases hmem with h0 | h1 | h2
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0; exact hfix₀
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1; exact hfix₁
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h2; exact hfix₂

end GeneralK2IntervalHelpers

section Subsection43TableRows

/-- **Subsection 4.3 Table Row 1 (`AV`, $\theta = 1/10, a = 2$, lines 567–569)**: exact 3-solution
classification and certified rational enclosures for `IsRootTIFixedPoint 2 (1/10) 2`, including
the square-coordinate box $[229/5000, 459/10000] \times [17/10, 1701/1000] \times
[41/5000, 83/10000]$. -/
theorem table_row1_av_classification :
    ∃ x₀ x₁ y₁ z₁ : ℝ,
      1348 / 1000 < x₀ ∧ x₀ < 1349 / 1000 ∧
      0 < x₁ ∧ 0 < y₁ ∧ 0 < z₁ ∧ z₁ < 1 ∧ x₁ ≠ y₁ ∧
      229 / 5000 ≤ x₁ ^ 2 ∧ x₁ ^ 2 ≤ 459 / 10000 ∧
      17 / 10 ≤ y₁ ^ 2 ∧ y₁ ^ 2 ≤ 1701 / 1000 ∧
      41 / 5000 ≤ z₁ ^ 2 ∧ z₁ ^ 2 ≤ 83 / 10000 ∧
      214 / 1000 ≤ x₁ ∧ x₁ ≤ 215 / 1000 ∧
      1303 / 1000 ≤ y₁ ∧ y₁ ≤ 1305 / 1000 ∧
      908 / 10000 ≤ z₁ ∧ z₁ ≤ 909 / 10000 ∧
      (x₀, x₀, 1) ≠ (x₁, y₁, z₁) ∧ (x₀, x₀, 1) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (IsRootTIFixedPoint 2 (1 / 10) 2 x y z ↔
          (x, y, z) = (x₀, x₀, 1) ∨ (x, y, z) = (x₁, y₁, z₁) ∨
            (x, y, z) = (y₁ / z₁, x₁ / z₁, z₁⁻¹))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsRootTIFixedPoint 2 (1 / 10) 2 t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsRootTIFixedPoint 2 (1 / 10) 2 t.1 t.2.1 t.2.2}).ncard = 2 := by
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have hA : (0 : ℝ) < 2 := by norm_num
  obtain ⟨x₀, hx₀L, hx₀U, hfix₀, huniq₀⟩ := existsUnique_scaled_diag_sol_box hθ hA
    (xL := 1348 / 1000) (xU := 1349 / 1000) (by norm_num) (by norm_num)
    (by rw [symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by rw [symmDiagDiff_eq, thetaSymm_def]; norm_num)
  obtain ⟨⟨ρ, hr1, hr2, _, hρ1, hfρ⟩, _⟩ := existsUnique_rho_of_one_lt_alpha
    (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹) (M := (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹)
    (α := (2 : ℝ) ^ 2) (r₁ := 695840 / 10 ^ 6) (r₂ := 695842 / 10 ^ 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [fRho_def]; norm_num) (by rw [fRho_def]; norm_num)
  obtain ⟨hu_lo, hu_hi⟩ := uFromRho_bounds_lt_one (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹)
    (α := (2 : ℝ) ^ 2) (uL := 84725 / 10 ^ 5) (uU := 84733 / 10 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) hr1 hr2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hz₁_lt1, hxy₁, hfix₁, hy₁', hx₁', hz₁_inv, hyx_ne,
    hfix₂, hne12, hzL, hzU, hz2L, hz2U, hsum, hdiff⟩ := exists_offDiag_pair_of_bounds
    hθ (by norm_num) hA (by norm_num) (by norm_num) hr1 hρ1.ne (by norm_num) hfρ
    (by norm_num) hu_lo hu_hi (by norm_num) (by norm_num) (zL := 9083 / 10 ^ 5)
    (zU := 9089 / 10 ^ 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxy_box := offDiag_xy_box_of_negM (T := 101 / 10) (M := -99 / 10) (A := 2) (AL := 2)
    (AU := 2) (r₁ := 695840 / 10 ^ 6) (r₂ := 695842 / 10 ^ 6) (zL := 9083 / 10 ^ 5)
    (zU := 9089 / 10 ^ 5) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) hr1.le hr2.le
    (by norm_num) (by norm_num) hzL hzU (by norm_num) hsum (by
      rw [show (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹ = 101 / 10 by norm_num,
        show (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹ = -99 / 10 by norm_num] at hdiff; exact hdiff)
  dsimp only at hxy_box
  obtain ⟨hne01, hne02, _, hclass⟩ := scaled_classification_of_pair hθ hA
    (by linarith only [hx₀L]) hfix₀ huniq₀ hx₁ hy₁ hz₁ hz₁_lt1 hxy₁ hfix₁
    hy₁' hx₁' hz₁_inv hyx_ne hfix₂ hne12
  obtain ⟨hnc3, hnc2⟩ := three_sols_ncard_classification
    ⟨by linarith only [hx₀L], by linarith only [hx₀L], zero_lt_one⟩
    ⟨hx₁, hy₁, hz₁⟩ ⟨hy₁', hx₁', inv_pos.mpr hz₁⟩
    hne01 hne02 hne12 ⟨rfl, rfl⟩ (Or.inl hxy₁) (Or.inl hyx_ne) hclass
  exact ⟨x₀, x₁, y₁, z₁, hx₀L, hx₀U, hx₁, hy₁, hz₁, hz₁_lt1, hxy₁,
    by nlinarith only [hxy_box.1], by nlinarith only [hx₁, hxy_box.2.1],
    by nlinarith only [hxy_box.2.2.1], by nlinarith only [hy₁, hxy_box.2.2.2],
    by linarith only [hz2L], by linarith only [hz2U],
    by linarith only [hxy_box.1], by linarith only [hxy_box.2.1],
    by linarith only [hxy_box.2.2.1], by linarith only [hxy_box.2.2.2],
    by linarith only [hzL], by linarith only [hzU],
    hne01, hne02, hne12, hclass, hnc3, hnc2⟩

/-- **Subsection 4.3 Table Row 1 (`ABC`, $\theta = 1/10, a = b = 2, c = 1$, lines 567–569)**: exact
3-solution classification and certified rational enclosures for `IsTIFixedPoint 2 (1/10) 2 2 1`,
placing $(u_1, v_1, w_1)$ in $[47/2000, 59/2500] \times [814/625, 521/400] \times
[19/2000, 6/625]$. -/
theorem table_row1_abc_classification :
    ∃ u₀ u₁ v₁ w₁ : ℝ,
      1345 / 1000 < u₀ ∧ u₀ < 1346 / 1000 ∧
      0 < u₁ ∧ 0 < v₁ ∧ 0 < w₁ ∧ w₁ < 1 ∧ u₁ ≠ v₁ ∧
      47 / 2000 ≤ u₁ ∧ u₁ ≤ 59 / 2500 ∧
      814 / 625 ≤ v₁ ∧ v₁ ≤ 521 / 400 ∧
      19 / 2000 ≤ w₁ ∧ w₁ ≤ 6 / 625 ∧
      (u₀, u₀, 1) ≠ (u₁, v₁, w₁) ∧ (u₀, u₀, 1) ≠ (v₁ / w₁, u₁ / w₁, w₁⁻¹) ∧
      (u₁, v₁, w₁) ≠ (v₁ / w₁, u₁ / w₁, w₁⁻¹) ∧
      (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        (IsTIFixedPoint 2 (1 / 10) 2 2 1 u v w ↔
          (u, v, w) = (u₀, u₀, 1) ∨ (u, v, w) = (u₁, v₁, w₁) ∨
            (u, v, w) = (v₁ / w₁, u₁ / w₁, w₁⁻¹))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsTIFixedPoint 2 (1 / 10) 2 2 1 t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsTIFixedPoint 2 (1 / 10) 2 2 1 t.1 t.2.1 t.2.2}).ncard = 2 := by
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have ha : (0 : ℝ) < 2 := by norm_num
  set A := Real.sqrt 2
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hA_sq : A ^ 2 = 2 := Real.sq_sqrt ha.le
  have hAL : (1414213 : ℝ) / 10 ^ 6 ≤ A := by
    rw [← Real.sqrt_sq (x := 1414213 / 10 ^ 6) (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hAU : A ≤ (1414214 : ℝ) / 10 ^ 6 := by
    rw [← Real.sqrt_sq (x := 1414214 / 10 ^ 6) (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨x₀, hx₀L, hx₀U, hfix₀, huniq₀⟩ := existsUnique_scaled_diag_sol_box hθ hA
    (xL := 11601 / 10 ^ 4) (xU := 116015 / 10 ^ 5) (by norm_num) (by norm_num)
    (by rw [hA_sq, symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by rw [hA_sq, symmDiagDiff_eq, thetaSymm_def]; norm_num)
  obtain ⟨⟨ρ, hr1, hr2, _, hρ1, hfρ⟩, _⟩ := existsUnique_rho_of_one_lt_alpha
    (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹) (M := (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹)
    (α := A ^ 2) (r₁ := 8337328 / 10 ^ 7) (r₂ := 8337329 / 10 ^ 7)
    (by norm_num) (by rw [hA_sq]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hA_sq]; norm_num)
    (by rw [fRho_def, hA_sq]; norm_num) (by rw [fRho_def, hA_sq]; norm_num)
  obtain ⟨hu_lo, hu_hi⟩ := uFromRho_bounds_lt_one (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹)
    (α := A ^ 2) (uL := 837480 / 10 ^ 6) (uU := 837485 / 10 ^ 6)
    (by norm_num) (by positivity) (by norm_num) hr1 hr2 (by norm_num) (by norm_num)
    (by rw [hA_sq]; norm_num) (by norm_num) (by norm_num)
    (by rw [hA_sq]; norm_num) (by rw [hA_sq]; norm_num)
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hz₁_lt1, hxy₁, hfix₁, hy₁', hx₁', hz₁_inv, hyx_ne,
    hfix₂, hne12, hzL, hzU, hz2L, hz2U, hsum, hdiff⟩ := exists_offDiag_pair_of_bounds
    hθ (by norm_num) hA (fun h ↦ by rw [h, one_pow] at hA_sq; norm_num at hA_sq)
    (by norm_num) hr1 hρ1.ne (by norm_num) hfρ (by norm_num) hu_lo hu_hi (by norm_num)
    (by rw [hA_sq]; norm_num) (zL := 97955 / 10 ^ 6) (zU := 97962 / 10 ^ 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxy_box := offDiag_xy_box_of_negM (T := 101 / 10) (M := -99 / 10) (A := A)
    (AL := 1414213 / 10 ^ 6) (AU := 1414214 / 10 ^ 6) (r₁ := 8337328 / 10 ^ 7)
    (r₂ := 8337329 / 10 ^ 7) (zL := 97955 / 10 ^ 6) (zU := 97962 / 10 ^ 6)
    (by norm_num) (by norm_num) hAL hAU (by norm_num) hr1.le hr2.le (by norm_num)
    (by norm_num) hzL hzU (by norm_num) hsum (by
      rw [show (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹ = 101 / 10 by norm_num,
        show (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹ = -99 / 10 by norm_num] at hdiff; exact hdiff)
  dsimp only at hxy_box
  obtain ⟨hne01, hne02, _, hclass_x⟩ := scaled_classification_of_pair hθ hA
    (by linarith only [hx₀L]) hfix₀ huniq₀ hx₁ hy₁ hz₁ hz₁_lt1 hxy₁ hfix₁
    hy₁' hx₁' hz₁_inv hyx_ne hfix₂ hne12
  obtain ⟨hu₀, hu₁, hv₁, hw₁, hne01', hne02', hne12', hclass_u⟩ := scaled_to_ti_three_sols
    hθ ha (by linarith only [hx₀L]) hx₁ hy₁ hz₁ hne01 hne02 hne12 hclass_x
  have hw₁_lt1 : z₁ ^ 2 < 1 := by nlinarith only [hz₁, hz₁_lt1]
  have huv₁_ne : x₁ ^ 2 ≠ y₁ ^ 2 := fun h ↦ hxy₁ (by nlinarith only [hx₁, hy₁, h])
  obtain ⟨hnc3, hnc2⟩ := three_sols_ncard_classification
    ⟨hu₀, hu₀, zero_lt_one⟩ ⟨hu₁, hv₁, hw₁⟩ ⟨div_pos hv₁ hw₁, div_pos hu₁ hw₁, inv_pos.mpr hw₁⟩
    hne01' hne02' hne12' ⟨rfl, rfl⟩ (Or.inl huv₁_ne) (Or.inr (by
      have : 1 < (z₁ ^ 2)⁻¹ := (one_lt_inv₀ hw₁).mpr hw₁_lt1; exact this.ne')) hclass_u
  refine ⟨x₀ ^ 2, x₁ ^ 2, y₁ ^ 2, z₁ ^ 2,
    by nlinarith only [hx₀L], by nlinarith only [hx₀L, hx₀U],
    hu₁, hv₁, hw₁, hw₁_lt1, huv₁_ne,
    by nlinarith only [hxy_box.1], by nlinarith only [hx₁, hxy_box.2.1],
    by nlinarith only [hxy_box.2.2.1], by nlinarith only [hy₁, hxy_box.2.2.2],
    by linarith only [hz2L], by linarith only [hz2U],
    hne01', hne02', hne12', hclass_u, hnc3, hnc2⟩

/-- **Subsection 4.3 Table Row 2 (`AV`, $\theta = 1/10, a = 1/2$, lines 572–574)**: exact 3-solution
classification and certified rational enclosures for `IsRootTIFixedPoint 2 (1/10) (1/2)`. -/
theorem table_row2_av_classification :
    ∃ x₀ x₁ y₁ z₁ : ℝ,
      74 / 100 < x₀ ∧ x₀ < 75 / 100 ∧
      0 < x₁ ∧ 0 < y₁ ∧ 0 < z₁ ∧ z₁ < 1 ∧ x₁ ≠ y₁ ∧
      1 / 20 ≤ x₁ ∧ x₁ ≤ 1 / 10 ∧
      3 / 4 ≤ y₁ ∧ y₁ ≤ 4 / 5 ∧
      3 / 20 ≤ z₁ ∧ z₁ ≤ 9 / 50 ∧
      (x₀, x₀, 1) ≠ (x₁, y₁, z₁) ∧ (x₀, x₀, 1) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      (x₁, y₁, z₁) ≠ (y₁ / z₁, x₁ / z₁, z₁⁻¹) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (IsRootTIFixedPoint 2 (1 / 10) (1 / 2) x y z ↔
          (x, y, z) = (x₀, x₀, 1) ∨ (x, y, z) = (x₁, y₁, z₁) ∨
            (x, y, z) = (y₁ / z₁, x₁ / z₁, z₁⁻¹))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsRootTIFixedPoint 2 (1 / 10) (1 / 2) t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsRootTIFixedPoint 2 (1 / 10) (1 / 2) t.1 t.2.1 t.2.2}).ncard = 2 := by
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have hA : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨x₀, hx₀L, hx₀U, hfix₀, huniq₀⟩ := existsUnique_scaled_diag_sol_box hθ hA
    (xL := 74 / 100) (xU := 75 / 100) (by norm_num) (by norm_num)
    (by rw [symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by rw [symmDiagDiff_eq, thetaSymm_def]; norm_num)
  obtain ⟨⟨ρ, hr1, hr2, h1ρ, _, hfρ⟩, _⟩ := existsUnique_rho_of_alpha_lt_one
    (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹) (M := (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹)
    (α := ((1 : ℝ) / 2) ^ 2) (r₁ := 1436 / 1000) (r₂ := 1438 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [fRho_def]; norm_num) (by rw [fRho_def]; norm_num)
  obtain ⟨hu_lo, hu_hi⟩ := uFromRho_bounds_gt_one (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹)
    (α := ((1 : ℝ) / 2) ^ 2) (uL := 75 / 100) (uU := 77 / 100)
    (by norm_num) (by norm_num) (by norm_num) hr1 hr2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hz₁_lt1, hxy₁, hfix₁, hy₁', hx₁', hz₁_inv, hyx_ne,
    hfix₂, hne12, hzL, hzU, _, _, hsum, hdiff⟩ := exists_offDiag_pair_of_bounds
    hθ (by norm_num) hA (by norm_num) (by norm_num) hr1 h1ρ.ne' (by norm_num) hfρ
    (by norm_num) hu_lo hu_hi (by norm_num) (by norm_num) (zL := 15 / 100)
    (zU := 18 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxy_box := offDiag_xy_box_of_negM (T := 101 / 10) (M := -99 / 10) (A := 1 / 2)
    (AL := 1 / 2) (AU := 1 / 2) (r₁ := 1436 / 1000) (r₂ := 1438 / 1000) (zL := 15 / 100)
    (zU := 18 / 100) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) hr1.le hr2.le
    (by norm_num) (by norm_num) hzL hzU (by norm_num) hsum (by
      rw [show (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹ = 101 / 10 by norm_num,
        show (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹ = -99 / 10 by norm_num] at hdiff; exact hdiff)
  dsimp only at hxy_box
  obtain ⟨hne01, hne02, _, hclass⟩ := scaled_classification_of_pair hθ hA
    (by linarith only [hx₀L]) hfix₀ huniq₀ hx₁ hy₁ hz₁ hz₁_lt1 hxy₁ hfix₁
    hy₁' hx₁' hz₁_inv hyx_ne hfix₂ hne12
  obtain ⟨hnc3, hnc2⟩ := three_sols_ncard_classification
    ⟨by linarith only [hx₀L], by linarith only [hx₀L], zero_lt_one⟩
    ⟨hx₁, hy₁, hz₁⟩ ⟨hy₁', hx₁', inv_pos.mpr hz₁⟩
    hne01 hne02 hne12 ⟨rfl, rfl⟩ (Or.inl hxy₁) (Or.inl hyx_ne) hclass
  exact ⟨x₀, x₁, y₁, z₁, hx₀L, hx₀U, hx₁, hy₁, hz₁, hz₁_lt1, hxy₁,
    by linarith only [hxy_box.1], by linarith only [hxy_box.2.1],
    by linarith only [hxy_box.2.2.1], by linarith only [hxy_box.2.2.2],
    by linarith only [hzL], by linarith only [hzU], hne01, hne02, hne12, hclass, hnc3, hnc2⟩

/-- **Subsection 4.3 Table Row 2 (`ABC`, $\theta = 1/10, a = b = 1/2, c = 1$, lines 572–574)**:
exact 3-solution classification and certified rational enclosures for
`IsTIFixedPoint 2 (1/10) (1/2) (1/2) 1`. -/
theorem table_row2_abc_classification :
    ∃ u₀ u₁ v₁ w₁ : ℝ,
      74 / 100 < u₀ ∧ u₀ < 75 / 100 ∧
      0 < u₁ ∧ 0 < v₁ ∧ 0 < w₁ ∧ w₁ < 1 ∧ u₁ ≠ v₁ ∧
      49 / 10000 ≤ u₁ ∧ u₁ ≤ 121 / 10000 ∧
      1849 / 2500 ≤ v₁ ∧ v₁ ≤ 81 / 100 ∧
      9 / 625 ≤ w₁ ∧ w₁ ≤ 9 / 400 ∧
      (u₀, u₀, 1) ≠ (u₁, v₁, w₁) ∧ (u₀, u₀, 1) ≠ (v₁ / w₁, u₁ / w₁, w₁⁻¹) ∧
      (u₁, v₁, w₁) ≠ (v₁ / w₁, u₁ / w₁, w₁⁻¹) ∧
      (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        (IsTIFixedPoint 2 (1 / 10) (1 / 2) (1 / 2) 1 u v w ↔
          (u, v, w) = (u₀, u₀, 1) ∨ (u, v, w) = (u₁, v₁, w₁) ∨
            (u, v, w) = (v₁ / w₁, u₁ / w₁, w₁⁻¹))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsTIFixedPoint 2 (1 / 10) (1 / 2) (1 / 2) 1 t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsTIFixedPoint 2 (1 / 10) (1 / 2) (1 / 2) 1 t.1 t.2.1 t.2.2}).ncard = 2 := by
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  set A := Real.sqrt (1 / 2)
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hA_sq : A ^ 2 = 1 / 2 := Real.sq_sqrt ha.le
  have hAL : (707 : ℝ) / 1000 ≤ A := by
    rw [← Real.sqrt_sq (x := 707 / 1000) (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hAU : A ≤ (708 : ℝ) / 1000 := by
    rw [← Real.sqrt_sq (x := 708 / 1000) (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨x₀, hx₀L, hx₀U, hfix₀, huniq₀⟩ := existsUnique_scaled_diag_sol_box hθ hA
    (xL := 861 / 1000) (xU := 866 / 1000) (by norm_num) (by norm_num)
    (by rw [hA_sq, symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by rw [hA_sq, symmDiagDiff_eq, thetaSymm_def]; norm_num)
  obtain ⟨⟨ρ, hr1, hr2, h1ρ, _, hfρ⟩, _⟩ := existsUnique_rho_of_alpha_lt_one
    (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹) (M := (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹)
    (α := A ^ 2) (r₁ := 1199 / 1000) (r₂ := 1200 / 1000)
    (by norm_num) (by rw [hA_sq]; norm_num) (by norm_num) (by norm_num)
    (by rw [hA_sq]; norm_num)
    (by rw [fRho_def, hA_sq]; norm_num) (by rw [fRho_def, hA_sq]; norm_num)
  obtain ⟨hu_lo, hu_hi⟩ := uFromRho_bounds_gt_one (T := (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹)
    (α := A ^ 2) (uL := 78 / 100) (uU := 80 / 100)
    (by norm_num) (by positivity) (by norm_num) hr1 hr2 (by norm_num)
    (by rw [hA_sq]; norm_num) (by norm_num) (by norm_num)
    (by rw [hA_sq]; norm_num) (by rw [hA_sq]; norm_num)
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hz₁_lt1, hxy₁, hfix₁, hy₁', hx₁', hz₁_inv, hyx_ne,
    hfix₂, hne12, hzL, hzU, hz2L, hz2U, hsum, hdiff⟩ := exists_offDiag_pair_of_bounds
    hθ (by norm_num) hA (fun h ↦ by rw [h, one_pow] at hA_sq; norm_num at hA_sq)
    (by norm_num) hr1 h1ρ.ne' (by norm_num) hfρ (by norm_num) hu_lo hu_hi (by norm_num)
    (by rw [hA_sq]; norm_num) (zL := 12 / 100) (zU := 15 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxy_box := offDiag_xy_box_of_negM (T := 101 / 10) (M := -99 / 10) (A := A)
    (AL := 707 / 1000) (AU := 708 / 1000) (r₁ := 1199 / 1000) (r₂ := 1200 / 1000)
    (zL := 12 / 100) (zU := 15 / 100) (by norm_num) (by norm_num) hAL hAU (by norm_num)
    hr1.le hr2.le (by norm_num) (by norm_num) hzL hzU (by norm_num) hsum (by
      rw [show (1 : ℝ) / 10 + ((1 : ℝ) / 10)⁻¹ = 101 / 10 by norm_num,
        show (1 : ℝ) / 10 - ((1 : ℝ) / 10)⁻¹ = -99 / 10 by norm_num] at hdiff; exact hdiff)
  dsimp only at hxy_box
  obtain ⟨hne01, hne02, _, hclass_x⟩ := scaled_classification_of_pair hθ hA
    (by linarith only [hx₀L]) hfix₀ huniq₀ hx₁ hy₁ hz₁ hz₁_lt1 hxy₁ hfix₁
    hy₁' hx₁' hz₁_inv hyx_ne hfix₂ hne12
  obtain ⟨hu₀, hu₁, hv₁, hw₁, hne01', hne02', hne12', hclass_u⟩ := scaled_to_ti_three_sols
    hθ ha (by linarith only [hx₀L]) hx₁ hy₁ hz₁ hne01 hne02 hne12 hclass_x
  have hw₁_lt1 : z₁ ^ 2 < 1 := by nlinarith only [hz₁, hz₁_lt1]
  have huv₁_ne : x₁ ^ 2 ≠ y₁ ^ 2 := fun h ↦ hxy₁ (by nlinarith only [hx₁, hy₁, h])
  obtain ⟨hnc3, hnc2⟩ := three_sols_ncard_classification
    ⟨hu₀, hu₀, zero_lt_one⟩ ⟨hu₁, hv₁, hw₁⟩ ⟨div_pos hv₁ hw₁, div_pos hu₁ hw₁, inv_pos.mpr hw₁⟩
    hne01' hne02' hne12' ⟨rfl, rfl⟩ (Or.inl huv₁_ne) (Or.inr (by
      have : 1 < (z₁ ^ 2)⁻¹ := (one_lt_inv₀ hw₁).mpr hw₁_lt1; exact this.ne')) hclass_u
  refine ⟨x₀ ^ 2, x₁ ^ 2, y₁ ^ 2, z₁ ^ 2,
    by nlinarith only [hx₀L], by nlinarith only [hx₀L, hx₀U],
    hu₁, hv₁, hw₁, hw₁_lt1, huv₁_ne,
    by nlinarith only [hxy_box.1], by nlinarith only [hx₁, hxy_box.2.1],
    by nlinarith only [hxy_box.2.2.1], by nlinarith only [hy₁, hxy_box.2.2.2],
    by linarith only [hz2L], by linarith only [hz2U],
    hne01', hne02', hne12', hclass_u, hnc3, hnc2⟩

/-- **Subsection 4.3 Table Row 3 (`ABC`, $\theta = 1/10, a = 1$, lines 576–578)**: exact 3-solution
classification `(1, 1, 1)`, `(k2BranchMinus 10, 1, k2BranchMinus 10)`, and
`(k2BranchPlus 10, 1, k2BranchPlus 10)` on $I_2$, with `ncard = 3` total positive solutions,
`ncard = 2` off-diagonal (`u ≠ v ∨ w ≠ 1`) solutions, and `0` solutions outside $I_2$. -/
theorem table_row3_abc_classification :
    let u₁ := k2BranchMinus 10; let u₂ := k2BranchPlus 10
    0 < u₁ ∧ u₁ < 1 ∧ 1 < u₂ ∧ u₁ * u₂ = 1 ∧
      ((1, 1, 1) : ℝ × ℝ × ℝ) ≠ (u₁, 1, u₁) ∧ ((1, 1, 1) : ℝ × ℝ × ℝ) ≠ (u₂, 1, u₂) ∧
      ((u₁, 1, u₁) : ℝ × ℝ × ℝ) ≠ (u₂, 1, u₂) ∧
      (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        (IsTIFixedPoint 2 (1 / 10) 1 1 1 u v w ↔
          (u, v, w) = (1, 1, 1) ∨ (u, v, w) = (u₁, 1, u₁) ∨ (u, v, w) = (u₂, 1, u₂))) ∧
      (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        IsTIFixedPoint 2 (1 / 10) 1 1 1 u v w → u = w ∧ v = 1) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsTIFixedPoint 2 (1 / 10) 1 1 1 t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsTIFixedPoint 2 (1 / 10) 1 1 1 t.1 t.2.1 t.2.2}).ncard = 2 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.2 ∨ t.2.1 ≠ 1) ∧
        IsTIFixedPoint 2 (1 / 10) 1 1 1 t.1 t.2.1 t.2.2}).ncard = 0 := by
  dsimp only
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨hu₁_pos, hu₁_lt1, hu₂_gt1, hprod⟩ := k2Branch_bounds (θ := 10) (by norm_num)
  have hinv : ((1 : ℝ) / 10)⁻¹ = 10 := by norm_num
  have hne01 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ (k2BranchMinus 10, 1, k2BranchMinus 10) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only at this; linarith only [hu₁_lt1, this]
  have hne02 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ (k2BranchPlus 10, 1, k2BranchPlus 10) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only at this; linarith only [hu₂_gt1, this]
  have hne12 : (k2BranchMinus 10, (1 : ℝ), k2BranchMinus 10) ≠
      (k2BranchPlus 10, 1, k2BranchPlus 10) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only at this; linarith only [hu₁_lt1, hu₂_gt1, this]
  have hclass : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
      (IsTIFixedPoint 2 (1 / 10) 1 1 1 u v w ↔
        (u, v, w) = (1, 1, 1) ∨ (u, v, w) = (k2BranchMinus 10, 1, k2BranchMinus 10) ∨
          (u, v, w) = (k2BranchPlus 10, 1, k2BranchPlus 10)) := by
    intro u v w hu hv hw
    rw [← tiRecursionOp_eq_self_iff (t := (u, v, w))]
    refine ⟨fun hfix ↦ ?_, fun hmem ↦ ?_⟩
    · rcases isTIFixedPoint_k2_uniform_mem_invariantPlanes hθ hu hv hw
        (tiRecursionOp_eq_self_iff.mp hfix) with (hI1 | hI2) | hI3
      · exact Or.inl ((fixedPoints_invariantPlane1 (k := 2) (by omega) hθ).1
          (by norm_num) _ hI1 |>.mp hfix)
      · have h := (fixedPoints_invariantPlane2_k2 hθ (by norm_num) hI2).mp hfix
        rwa [hinv] at h
      · exact Or.inl ((fixedPoints_invariantPlane3 (k := 2) (by omega) hθ hI3).mp hfix)
    · rcases hmem with h0 | h1 | h2
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0
        exact tiRecursionOp_eq_self_iff.mpr (exists_tiFixedPoint_regimes (k := 2) (by omega) hθ).1
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
        have h := (fixedPoints_invariantPlane2_k2 hθ (by norm_num)
          ⟨⟨hu₁_pos, zero_lt_one, hu₁_pos⟩, rfl, rfl⟩).mpr (Or.inr (Or.inl (by rw [hinv])))
        exact h
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h2
        have h := (fixedPoints_invariantPlane2_k2 hθ (by norm_num)
          ⟨⟨zero_lt_one.trans hu₂_gt1, zero_lt_one, zero_lt_one.trans hu₂_gt1⟩, rfl, rfl⟩).mpr
          (Or.inr (Or.inr (by rw [hinv])))
        exact h
  have hI2_only : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
      IsTIFixedPoint 2 (1 / 10) 1 1 1 u v w → u = w ∧ v = 1 := by
    intro u v w hu hv hw hfix
    rcases (hclass u v w hu hv hw).mp hfix with h0 | h1 | h2
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h2; exact ⟨rfl, rfl⟩
  obtain ⟨hnc3, hnc2⟩ := three_sols_ncard_classification
    ⟨(zero_lt_one : (0 : ℝ) < 1), zero_lt_one, zero_lt_one⟩ ⟨hu₁_pos, zero_lt_one, hu₁_pos⟩
    ⟨zero_lt_one.trans hu₂_gt1, zero_lt_one, zero_lt_one.trans hu₂_gt1⟩
    hne01 hne02 hne12 ⟨rfl, rfl⟩ (Or.inl hu₁_lt1.ne) (Or.inl hu₂_gt1.ne') hclass
  have hemp : {t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.2 ∨ t.2.1 ≠ 1) ∧
      IsTIFixedPoint 2 (1 / 10) 1 1 1 t.1 t.2.1 t.2.2} = ∅ := by
    ext ⟨u, v, w⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu hv hw hd hfix
    obtain ⟨huw, hv1⟩ := hI2_only u v w hu hv hw hfix
    exact hd.elim (fun h ↦ h huw) (fun h ↦ h hv1)
  exact ⟨hu₁_pos, hu₁_lt1, hu₂_gt1, hprod, hne01, hne02, hne12, hclass, hI2_only, hnc3, hnc2,
    hemp ▸ Set.ncard_empty _⟩

/-- **Subsection 4.3 Table Row 3 (`AV`, $\theta = 1/10, a = 1$, lines 576–578)**: exact 3-solution
classification in square-root coordinates for `IsRootTIFixedPoint 2 (1/10) 1`. -/
theorem table_row3_av_classification :
    let x₁ := Real.sqrt (k2BranchMinus 10); let x₂ := Real.sqrt (k2BranchPlus 10)
    0 < x₁ ∧ x₁ < 1 ∧ 1 < x₂ ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (IsRootTIFixedPoint 2 (1 / 10) 1 x y z ↔
          (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (x₁, 1, x₁) ∨ (x, y, z) = (x₂, 1, x₂))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsRootTIFixedPoint 2 (1 / 10) 1 t.1 t.2.1 t.2.2}).ncard = 3 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsRootTIFixedPoint 2 (1 / 10) 1 t.1 t.2.1 t.2.2}).ncard = 2 := by
  dsimp only
  obtain ⟨hu₁_pos, hu₁_lt1, hu₂_gt1, _, _, _, _, hclass_u, _, _, _, _⟩ :=
    table_row3_abc_classification
  set x₁ := Real.sqrt (k2BranchMinus 10); set x₂ := Real.sqrt (k2BranchPlus 10)
  have hx₁_pos : 0 < x₁ := Real.sqrt_pos.mpr hu₁_pos
  have hx₂_pos : 0 < x₂ := Real.sqrt_pos.mpr (zero_lt_one.trans hu₂_gt1)
  have hx₁_sq : x₁ ^ 2 = k2BranchMinus 10 := Real.sq_sqrt hu₁_pos.le
  have hx₂_sq : x₂ ^ 2 = k2BranchPlus 10 := Real.sq_sqrt (zero_lt_one.trans hu₂_gt1).le
  have hx₁_lt1 : x₁ < 1 := by nlinarith only [hx₁_pos, hx₁_sq, hu₁_lt1]
  have hx₂_gt1 : 1 < x₂ := by nlinarith only [hx₂_pos, hx₂_sq, hu₂_gt1]
  have hclass_x : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (IsRootTIFixedPoint 2 (1 / 10) 1 x y z ↔
        (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (x₁, 1, x₁) ∨ (x, y, z) = (x₂, 1, x₂)) := by
    intro x y z hx hy hz
    rw [isRootTIFixedPoint_iff_isTIFixedPoint (k :=
      2) (by omega) (by norm_num) zero_lt_one hx hy hz,
      one_pow, hclass_u _ _ _ (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)]
    have sq_eq_one : ∀ {s : ℝ}, 0 < s → (s ^ 2 = 1 ↔ s = 1) :=
      fun hs ↦ ⟨fun h ↦ by nlinarith only [hs, h], fun h ↦ by rw [h, one_pow]⟩
    have sq_eq_iff : ∀ {s t : ℝ}, 0 < s → 0 < t → (s ^ 2 = t ^ 2 ↔ s = t) :=
      fun hs ht ↦ ⟨fun h ↦ by nlinarith only [hs, ht, h], fun h ↦ by rw [h]⟩
    simp only [Prod.mk.injEq, ← hx₁_sq, ← hx₂_sq, sq_eq_one hx, sq_eq_one hy, sq_eq_one hz,
      sq_eq_iff hx hx₁_pos, sq_eq_iff hz hx₁_pos, sq_eq_iff hx hx₂_pos, sq_eq_iff hz hx₂_pos]
  have hne01 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ (x₁, 1, x₁) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only at this; linarith only [hx₁_lt1, this]
  have hne02 : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ (x₂, 1, x₂) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only at this; linarith only [hx₂_gt1, this]
  have hne12 : (x₁, (1 : ℝ), x₁) ≠ (x₂, 1, x₂) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only at this; linarith only [hx₁_lt1, hx₂_gt1, this]
  obtain ⟨hnc3, hnc2⟩ := three_sols_ncard_classification
    ⟨(zero_lt_one : (0 : ℝ) < 1), zero_lt_one, zero_lt_one⟩ ⟨hx₁_pos, zero_lt_one, hx₁_pos⟩
    ⟨hx₂_pos, zero_lt_one, hx₂_pos⟩
    hne01 hne02 hne12 ⟨rfl, rfl⟩ (Or.inl hx₁_lt1.ne) (Or.inl hx₂_gt1.ne') hclass_x
  exact ⟨hx₁_pos, hx₁_lt1, hx₂_gt1, hclass_x, hnc3, hnc2⟩

/-- **Subsection 4.3 Table Row 4 (`ABC` & `AV`, $\theta = 13/10, a = 1$, line 580)**: $(1, 1, 1)$ is
the unique positive fixed point of both `IsTIFixedPoint 2 (13/10) 1 1 1` and
`IsRootTIFixedPoint 2 (13/10) 1` (`ncard = 1` total, `ncard = 0` off-diagonal). -/
theorem table_row4_classification :
    (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
      (IsTIFixedPoint 2 (13 / 10) 1 1 1 u v w ↔ (u, v, w) = (1, 1, 1))) ∧
    ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      IsTIFixedPoint 2 (13 / 10) 1 1 1 t.1 t.2.1 t.2.2}).ncard = 1 ∧
    ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
      IsTIFixedPoint 2 (13 / 10) 1 1 1 t.1 t.2.1 t.2.2}).ncard = 0 ∧
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (IsRootTIFixedPoint 2 (13 / 10) 1 x y z ↔ (x, y, z) = (1, 1, 1))) ∧
    ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      IsRootTIFixedPoint 2 (13 / 10) 1 t.1 t.2.1 t.2.2}).ncard = 1 ∧
    ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
      IsRootTIFixedPoint 2 (13 / 10) 1 t.1 t.2.1 t.2.2}).ncard = 0 := by
  have hθ : (0 : ℝ) < 13 / 10 := by norm_num
  have hclass_u : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
      (IsTIFixedPoint 2 (13 / 10) 1 1 1 u v w ↔ (u, v, w) = (1, 1, 1)) := by
    intro u v w hu hv hw
    rw [← tiRecursionOp_eq_self_iff (t := (u, v, w))]
    refine ⟨fun hfix ↦ ?_, fun h0 ↦ ?_⟩
    · rcases isTIFixedPoint_k2_uniform_mem_invariantPlanes hθ hu hv hw
        (tiRecursionOp_eq_self_iff.mp hfix) with (hI1 | hI2) | hI3
      · exact (fixedPoints_invariantPlane1 (k := 2) (by omega) hθ).1 (by norm_num) _ hI1 |>.mp hfix
      · exact (fixedPoints_invariantPlane2 (k := 2) (by omega) hθ).1 (by norm_num) _ hI2 |>.mp hfix
      · exact (fixedPoints_invariantPlane3 (k := 2) (by omega) hθ hI3).mp hfix
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0
      exact tiRecursionOp_eq_self_iff.mpr (exists_tiFixedPoint_regimes (k := 2) (by omega) hθ).1
  have hclass_x : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (IsRootTIFixedPoint 2 (13 / 10) 1 x y z ↔ (x, y, z) = (1, 1, 1)) := by
    intro x y z hx hy hz
    rw [isRootTIFixedPoint_iff_isTIFixedPoint (k := 2) (by omega) hθ zero_lt_one hx hy hz,
      one_pow, hclass_u _ _ _ (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)]
    have sq_eq_one : ∀ {s : ℝ}, 0 < s → (s ^ 2 = 1 ↔ s = 1) :=
      fun hs ↦ ⟨fun h ↦ by nlinarith only [hs, h], fun h ↦ by rw [h, one_pow]⟩
    simp only [Prod.mk.injEq, sq_eq_one hx, sq_eq_one hy, sq_eq_one hz]
  obtain ⟨hnc1_u, hnc0_u⟩ := unique_sol_ncard_classification
    ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩ ⟨rfl, rfl⟩ hclass_u
  obtain ⟨hnc1_x, hnc0_x⟩ := unique_sol_ncard_classification
    ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩ ⟨rfl, rfl⟩ hclass_x
  exact ⟨hclass_u, hnc1_u, hnc0_u, hclass_x, hnc1_x, hnc0_x⟩

private lemma scaled_unique_diag_classification {θ A xL xU r₁ r₂ : ℝ}
    (hθ : 0 < θ) (hM : θ - θ⁻¹ ≠ 0) (hA : 0 < A) (hA1 : A ≠ 1) (hα1 : A ^ 2 < 1)
    (hxL : 0 < xL) (hxU : 0 < xU)
    (hgL : symmDiagDiff 2 θ (A ^ 2) (xL ^ 2) < 0)
    (hgU : 0 < symmDiagDiff 2 θ (A ^ 2) (xU ^ 2))
    (hr1 : 1 ≤ r₁) (hr12 : r₁ < r₂) (hr2α : A ^ 2 * r₂ ^ 3 < 1)
    (hf1 : 0 < fRho (θ + θ⁻¹) (θ - θ⁻¹) (A ^ 2) r₁)
    (hf2 : fRho (θ + θ⁻¹) (θ - θ⁻¹) (A ^ 2) r₂ < 0)
    (hTr1 : 2 < (θ + θ⁻¹) * r₁)
    (hlo : 0 ≤ ((θ + θ⁻¹) * r₁ - 2) * (1 - A ^ 2 * r₂ ^ 3))
    (hhi : ((θ + θ⁻¹) * r₂ - 2) * (1 - A ^ 2 * r₁ ^ 3) ≤ 1 / 2 * (4 * (r₁ ^ 2 - 1))) :
    ∃ x₀ : ℝ, xL < x₀ ∧ x₀ < xU ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (IsScaledRootTIFixedPoint θ A x y z ↔ (x, y, z) = (x₀, x₀, 1))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsScaledRootTIFixedPoint θ A t.1 t.2.1 t.2.2}).ncard = 1 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsScaledRootTIFixedPoint θ A t.1 t.2.1 t.2.2}).ncard = 0 := by
  obtain ⟨x₀, hx₀L, hx₀U, hfix₀, huniq₀⟩ := existsUnique_scaled_diag_sol_box hθ hA hxL hxU hgL hgU
  obtain ⟨⟨ρ₀, hr1_0, hr2_0, _, _, hfρ₀⟩, huniq_ρ⟩ := existsUnique_rho_of_alpha_lt_one
    hM (sq_pos_of_pos hA) hr1 hr12 hr2α hf1 hf2
  have hno : ∀ (x y z : ℝ), 0 < x → 0 < y → 0 < z → (x ≠ y ∨ z ≠ 1) →
      ¬ IsScaledRootTIFixedPoint θ A x y z :=
    fun x y z hx hy hz hoff ↦ no_offDiag_of_uFromRho_le_half hθ hA hA1 (fun ρ _ _ hdom hf ↦ by
      rcases hdom with ⟨_, h1ρ, hαρ⟩ | ⟨hgt, _, _⟩
      · have hρ₀_lt : ρ₀ ^ 3 < r₂ ^ 3 :=
          pow_lt_pow_left₀ hr2_0 (zero_le_one.trans (hr1.trans_lt hr1_0).le) (by norm_num)
        obtain rfl := huniq_ρ.unique ⟨h1ρ, hαρ, hf⟩ ⟨hr1.trans_lt hr1_0,
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hρ₀_lt (sq_pos_of_pos hA)) hr2α.le, hfρ₀⟩
        exact (uFromRho_bounds_gt_one (by positivity) (sq_pos_of_pos hA) hr1 hr1_0 hr2_0
          hTr1 hr2α le_rfl (by norm_num) (by simpa only [zero_mul] using hlo) hhi).2.le
      · exact absurd hgt hα1.not_gt) hx hy hz hoff
  have hclass : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (IsScaledRootTIFixedPoint θ A x y z ↔ (x, y, z) = (x₀, x₀, 1)) := by
    intro x y z hx hy hz
    refine ⟨fun hfix ↦ ?_, fun h0 ↦ ?_⟩
    · by_cases hdiag : x = y ∧ z = 1
      · rcases hdiag with ⟨rfl, rfl⟩; rw [huniq₀ x hx hfix]
      · exact (hno x y z hx hy hz (by tauto) hfix).elim
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0; exact hfix₀
  obtain ⟨hnc1, hnc0⟩ := unique_sol_ncard_classification
    ⟨hxL.trans hx₀L, hxL.trans hx₀L, zero_lt_one⟩ ⟨rfl, rfl⟩ hclass
  exact ⟨x₀, hx₀L, hx₀U, hclass, hnc1, hnc0⟩

/-- **Subsection 4.3 Table Row 5 (`AV` & `ABC`, $\theta = 13/10, a = 1/2$, line 582)**: unique
positive diagonal solution `(x₀, x₀, 1)` (`50/100 < x₀ < 52/100` for `AV`, `48/100 < u₀ < 52/100`
for `ABC`), zero off-diagonal solutions, and `ncard = 1` total positive solution. -/
theorem table_row5_classification :
    (∃ x₀ : ℝ, 50 / 100 < x₀ ∧ x₀ < 52 / 100 ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (IsRootTIFixedPoint 2 (13 / 10) (1 / 2) x y z ↔ (x, y, z) = (x₀, x₀, 1))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsRootTIFixedPoint 2 (13 / 10) (1 / 2) t.1 t.2.1 t.2.2}).ncard = 1 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsRootTIFixedPoint 2 (13 / 10) (1 / 2) t.1 t.2.1 t.2.2}).ncard = 0) ∧
    (∃ u₀ : ℝ, 48 / 100 < u₀ ∧ u₀ < 52 / 100 ∧
      (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        (IsTIFixedPoint 2 (13 / 10) (1 / 2) (1 / 2) 1 u v w ↔ (u, v, w) = (u₀, u₀, 1))) ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        IsTIFixedPoint 2 (13 / 10) (1 / 2) (1 / 2) 1 t.1 t.2.1 t.2.2}).ncard = 1 ∧
      ({t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ (t.1 ≠ t.2.1 ∨ t.2.2 ≠ 1) ∧
        IsTIFixedPoint 2 (13 / 10) (1 / 2) (1 / 2) 1 t.1 t.2.1 t.2.2}).ncard = 0) := by
  have hθ : (0 : ℝ) < 13 / 10 := by norm_num
  obtain ⟨x₀, hx₀L, hx₀U, hclass_x, hnc1_x, hnc0_x⟩ := scaled_unique_diag_classification
    (θ := 13 / 10) (A := 1 / 2) (xL := 50 / 100) (xU := 52 / 100)
    (r₁ := 105 / 100) (r₂ := 11 / 10) hθ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by rw [symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [fRho_def]; norm_num) (by rw [fRho_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  set A := Real.sqrt (1 / 2)
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hA_sq : A ^ 2 = 1 / 2 := Real.sq_sqrt ha.le
  obtain ⟨x₀', hx₀'L, hx₀'U, hclass_x', _, _⟩ := scaled_unique_diag_classification
    (θ := 13 / 10) (A := A) (xL := 71 / 100) (xU := 72 / 100)
    (r₁ := 103 / 100) (r₂ := 105 / 100) hθ (by norm_num) hA
    (fun h ↦ by rw [h, one_pow] at hA_sq; norm_num at hA_sq)
    (by rw [hA_sq]; norm_num) (by norm_num) (by norm_num)
    (by rw [hA_sq, symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by rw [hA_sq, symmDiagDiff_eq, thetaSymm_def]; norm_num)
    (by norm_num) (by norm_num) (by rw [hA_sq]; norm_num)
    (by rw [fRho_def, hA_sq]; norm_num) (by rw [fRho_def, hA_sq]; norm_num)
    (by norm_num) (by rw [hA_sq]; norm_num) (by rw [hA_sq]; norm_num)
  have hx₀' : 0 < x₀' := by linarith only [hx₀'L]
  have hclass_u : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
      (IsTIFixedPoint 2 (13 / 10) (1 / 2) (1 / 2) 1 u v w ↔
        (u, v, w) = (x₀' ^ 2, x₀' ^ 2, 1)) := by
    intro u v w hu hv hw
    rw [isTIFixedPoint_k2_iff_scaled hθ ha hu hv hw,
      hclass_x' _ _ _ (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hw)]
    have sq_eq_iff : ∀ {s t : ℝ}, 0 < s → 0 < t → (Real.sqrt s = t ↔ s = t ^ 2) :=
      fun hs ht ↦ ⟨fun h ↦ by rw [← h, Real.sq_sqrt hs.le], fun h ↦ by rw [h, Real.sqrt_sq ht.le]⟩
    simp only [Prod.mk.injEq, sq_eq_iff hu hx₀', sq_eq_iff hv hx₀',
      sq_eq_iff hw zero_lt_one, one_pow]
  obtain ⟨hnc1_u, hnc0_u⟩ := unique_sol_ncard_classification
    ⟨sq_pos_of_pos hx₀', sq_pos_of_pos hx₀', zero_lt_one⟩ ⟨rfl, rfl⟩ hclass_u
  exact ⟨⟨x₀, hx₀L, hx₀U, hclass_x, hnc1_x, hnc0_x⟩,
    ⟨x₀' ^ 2, by nlinarith only [hx₀'L], by nlinarith only [hx₀'L, hx₀'U],
      hclass_u, hnc1_u, hnc0_u⟩⟩

end Subsection43TableRows

section SGMMultiplicityPosteriorAndCounterexample

/-- **SGM multiplicity and non-vacuity across all five Subsection 4.3 table rows**:
1. For $\theta = 1/10$ and $a \in \{2, 1/2, 1\}$ with a symmetric channel (`IsSymmChannel p`),
   there exist three pairwise distinct translation-invariant splitting Gibbs measures on
   `cayleyTreeGraph 2`.
2. For $\theta = 13/10$ and $a \in \{1, 1/2\}$ with a symmetric emission channel, there is a
   unique positive translation-invariant splitting Gibbs measure on `cayleyTreeGraph 2`.
3. Every one of the five parameter pairs $(\theta, a)$ is realized by an explicit triple
   $(\beta, J, p)$ with `IsSymmChannel p`. -/
theorem table_sgm_multiplicity_regimes :
    (∀ (β J : ℝ) (p : Bool → Bool → ℝ),
      Real.exp (2 * J * β) = 1 / 10 → IsSymmChannel p →
      channelParamA β p ∈ ({2, 1 / 2, 1} : Set ℝ) →
      ∃ (u₀ v₀ w₀ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ)
        (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hw₀ : 0 < w₀)
        (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hw₁ : 0 < w₁)
        (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) (hw₂ : 0 < w₂)
        (hf₀ : IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₀ v₀ w₀)
        (hf₁ : IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₁ v₁ w₁)
        (hf₂ : IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₂ v₂ w₂),
        tiSplittingGibbsMeasure 2 β J p hu₀ hv₀ hw₀ hf₀ ≠
          tiSplittingGibbsMeasure 2 β J p hu₁ hv₁ hw₁ hf₁ ∧
        tiSplittingGibbsMeasure 2 β J p hu₀ hv₀ hw₀ hf₀ ≠
          tiSplittingGibbsMeasure 2 β J p hu₂ hv₂ hw₂ hf₂ ∧
        tiSplittingGibbsMeasure 2 β J p hu₁ hv₁ hw₁ hf₁ ≠
          tiSplittingGibbsMeasure 2 β J p hu₂ hv₂ hw₂ hf₂) ∧
    (∀ (β J : ℝ) (p : Bool → Bool → ℝ),
      Real.exp (2 * J * β) = 13 / 10 → IsSymmChannel p →
      channelParamA β p ∈ ({1, 1 / 2} : Set ℝ) →
      ∃ (u₀ : ℝ) (hu₀ : 0 < u₀)
        (hf₀ : IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₀ u₀ 1),
        ∀ {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
          (hf : IsTIFixedPoint 2 (Real.exp (2 * J * β))
            (channelParamA β p) (channelParamB β p) (channelParamC β p) u v w),
          tiSplittingGibbsMeasure 2 β J p hu hv hw hf =
            tiSplittingGibbsMeasure 2 β J p hu₀ hu₀ zero_lt_one hf₀) ∧
    (∀ θ a : ℝ, (θ, a) ∈ ({(1 / 10, 2), (1 / 10, 1 / 2), (1 / 10, 1),
        (13 / 10, 1), (13 / 10, 1 / 2)} : Set (ℝ × ℝ)) →
      ∃ (β J : ℝ) (p : Bool → Bool → ℝ),
        IsSymmChannel p ∧ Real.exp (2 * J * β) = θ ∧ channelParamA β p = a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β J p hθ hp ha_mem
    obtain ⟨hb, hc⟩ := hp.channelParams β
    suffices h3 : ∃ u₀ v₀ w₀ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ,
        0 < u₀ ∧ 0 < v₀ ∧ 0 < w₀ ∧ 0 < u₁ ∧ 0 < v₁ ∧ 0 < w₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧ 0 < w₂ ∧
        (u₀, v₀, w₀) ≠ (u₁, v₁, w₁) ∧ (u₀, v₀, w₀) ≠ (u₂, v₂, w₂) ∧
        (u₁, v₁, w₁) ≠ (u₂, v₂, w₂) ∧
        IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₀ v₀ w₀ ∧
        IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₁ v₁ w₁ ∧
        IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₂ v₂ w₂ by
      rcases h3 with ⟨u₀, v₀, w₀, u₁, v₁, w₁, u₂, v₂, w₂,
        hu₀, hv₀, hw₀, hu₁, hv₁, hw₁, hu₂, hv₂, hw₂, h01, h02, h12, hf₀, hf₁, hf₂⟩
      exact ⟨u₀, v₀, w₀, u₁, v₁, w₁, u₂, v₂, w₂, hu₀, hv₀, hw₀, hu₁, hv₁, hw₁, hu₂, hv₂, hw₂,
        hf₀, hf₁, hf₂,
        tiSplittingGibbsMeasure_ne_of_ne 2 β J p hu₀ hv₀ hw₀ hu₁ hv₁ hw₁ hf₀ hf₁ h01,
        tiSplittingGibbsMeasure_ne_of_ne 2 β J p hu₀ hv₀ hw₀ hu₂ hv₂ hw₂ hf₀ hf₂ h02,
        tiSplittingGibbsMeasure_ne_of_ne 2 β J p hu₁ hv₁ hw₁ hu₂ hv₂ hw₂ hf₁ hf₂ h12⟩
    rw [hθ, hb, hc]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem
    rcases ha_mem with ha2 | ha12 | ha1
    · rw [ha2]
      obtain ⟨u₀, u₁, v₁, w₁, hu₀L, _, hu₁, hv₁, hw₁, _, _, _, _, _, _, _, _,
        hne01, hne02, hne12, hclass, _, _⟩ := table_row1_abc_classification
      have hu₀ : 0 < u₀ := by linarith only [hu₀L]
      exact ⟨u₀, u₀, 1, u₁, v₁, w₁, v₁ / w₁, u₁ / w₁, w₁⁻¹,
        hu₀, hu₀, zero_lt_one, hu₁, hv₁, hw₁, div_pos hv₁ hw₁, div_pos hu₁ hw₁, inv_pos.mpr hw₁,
        hne01, hne02, hne12,
        (hclass u₀ u₀ 1 hu₀ hu₀ zero_lt_one).mpr (Or.inl rfl),
        (hclass u₁ v₁ w₁ hu₁ hv₁ hw₁).mpr (Or.inr (Or.inl rfl)),
        (hclass _ _ _ (div_pos hv₁ hw₁) (div_pos hu₁ hw₁) (inv_pos.mpr hw₁)).mpr
          (Or.inr (Or.inr rfl))⟩
    · rw [ha12]
      obtain ⟨u₀, u₁, v₁, w₁, hu₀L, _, hu₁, hv₁, hw₁, _, _, _, _, _, _, _, _,
        hne01, hne02, hne12, hclass, _, _⟩ := table_row2_abc_classification
      have hu₀ : 0 < u₀ := by linarith only [hu₀L]
      exact ⟨u₀, u₀, 1, u₁, v₁, w₁, v₁ / w₁, u₁ / w₁, w₁⁻¹,
        hu₀, hu₀, zero_lt_one, hu₁, hv₁, hw₁, div_pos hv₁ hw₁, div_pos hu₁ hw₁, inv_pos.mpr hw₁,
        hne01, hne02, hne12,
        (hclass u₀ u₀ 1 hu₀ hu₀ zero_lt_one).mpr (Or.inl rfl),
        (hclass u₁ v₁ w₁ hu₁ hv₁ hw₁).mpr (Or.inr (Or.inl rfl)),
        (hclass _ _ _ (div_pos hv₁ hw₁) (div_pos hu₁ hw₁) (inv_pos.mpr hw₁)).mpr
          (Or.inr (Or.inr rfl))⟩
    · rw [ha1]
      obtain ⟨hu₁, _, hu₂_gt1, _, hne01, hne02, hne12, hclass, _, _, _, _⟩ :=
        table_row3_abc_classification
      have hu₂ : 0 < k2BranchPlus 10 := zero_lt_one.trans hu₂_gt1
      exact ⟨1, 1, 1, k2BranchMinus 10, 1, k2BranchMinus 10,
        k2BranchPlus 10, 1, k2BranchPlus 10,
        zero_lt_one, zero_lt_one, zero_lt_one, hu₁, zero_lt_one, hu₁, hu₂, zero_lt_one, hu₂,
        hne01, hne02, hne12,
        (hclass 1 1 1 zero_lt_one zero_lt_one zero_lt_one).mpr (Or.inl rfl),
        (hclass _ 1 _ hu₁ zero_lt_one hu₁).mpr (Or.inr (Or.inl rfl)),
        (hclass _ 1 _ hu₂ zero_lt_one hu₂).mpr (Or.inr (Or.inr rfl))⟩
  · intro β J p hθ hp ha_mem
    obtain ⟨hb, hc⟩ := hp.channelParams β
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem
    rcases ha_mem with ha1 | ha12
    · obtain ⟨hclass, _, _, _, _, _⟩ := table_row4_classification
      have hf₀ : IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) 1 1 1 := by
        rw [hθ, hb, hc, ha1]
        exact (hclass 1 1 1 zero_lt_one zero_lt_one zero_lt_one).mpr rfl
      refine ⟨1, zero_lt_one, hf₀, fun {u v w} hu hv hw hf ↦ ?_⟩
      have hf' : IsTIFixedPoint 2 (13 / 10) 1 1 1 u v w := by rwa [hθ, hb, hc, ha1] at hf
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ (hclass u v w hu hv hw).mp hf'
      rfl
    · obtain ⟨_, ⟨u₀, hu₀L, _, hclass, _, _⟩⟩ := table_row5_classification
      have hu₀ : 0 < u₀ := by linarith only [hu₀L]
      have hf₀ : IsTIFixedPoint 2 (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p) u₀ u₀ 1 := by
        rw [hθ, hb, hc, ha12]
        exact (hclass u₀ u₀ 1 hu₀ hu₀ zero_lt_one).mpr rfl
      refine ⟨u₀, hu₀, hf₀, fun {u v w} hu hv hw hf ↦ ?_⟩
      have hf' : IsTIFixedPoint 2 (13 / 10) (1 / 2) (1 / 2) 1 u v w := by
        rwa [hθ, hb, hc, ha12] at hf
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ (hclass u v w hu hv hw).mp hf'
      rfl
  · intro θ a hmem
    have hpos : 0 < θ ∧ 0 < a := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by norm_num, by norm_num⟩
    refine ⟨1, Real.log θ / 2, fun s σ ↦ if s = σ then 0 else Real.log a,
      ⟨by simp, by simp⟩, ?_, ?_⟩
    · rw [show 2 * (Real.log θ / 2) * 1 = Real.log θ by ring, Real.exp_log hpos.1]
    · rw [channelParamA_def]; simp [Real.exp_log hpos.2]

private lemma div_bounds_of_box_table {D DL DU : ℝ} (x a b xL xU : ℝ) (hD : 0 < D)
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hDL : DL ≤ D) (hDU : D ≤ DU)
    (ha : 0 ≤ a := by norm_num) (hb : 0 ≤ b := by norm_num)
    (hlo : a * DU < xL := by norm_num) (hhi : xU < b * DL := by norm_num) :
    a < x / D ∧ x / D < b :=
  ⟨(lt_div_iff₀ hD).mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDU ha) (hlo.trans_le hxL)),
   (div_lt_iff₀ hD).mpr (lt_of_lt_of_le (hxU.trans_lt hhi) (mul_le_mul_of_nonneg_left hDL hb))⟩

/-- **Unconditional $\mu_3$ single-edge posterior theorem ($\theta = 1/10, a = b = 2, c = 1$)**:
combines `table_row1_abc_classification` with exact single-edge posterior evaluation to prove
unconditionally that the small off-diagonal fixed point $(u_1, v_1, w_1)$ (inducing the third
splitting Gibbs measure $\mu_3$) satisfies all eight rational posterior enclosures and refutes
the Subsection 5.1 MAP claim (line 682). -/
theorem unconditional_mu3_edgeCondProb_abc :
    ∃ u₁ v₁ w₁ : ℝ,
      0 < u₁ ∧ 0 < v₁ ∧ 0 < w₁ ∧ w₁ < 1 ∧ u₁ ≠ v₁ ∧
      IsTIFixedPoint 2 (1 / 10) 2 2 1 u₁ v₁ w₁ ∧
      let z : Bool → Bool → ℝ := fun s σ ↦
        match s, σ with
        | false, false => 1 | false, true => u₁ / 2 | true, false => v₁ / 2 | true, true => w₁
      let μ s₁ s₂ σ₁ σ₂ := edgeCondProb (1 / 10) 2 2 1 z s₁ s₂ σ₁ σ₂
      (17 / 1000 < μ true true true true ∧ μ true true true true < 19 / 1000) ∧
      (43 / 100 < μ false true true true ∧ μ false true true true < 45 / 100) ∧
      (43 / 100 < μ true false true true ∧ μ true false true true < 45 / 100) ∧
      (106 / 1000 < μ false false true true ∧ μ false false true true < 110 / 1000) ∧
      (28 / 1000 < μ true true false true ∧ μ true true false true < 29 / 1000) ∧
      (21 / 100 < μ false true false true ∧ μ false true false true < 22 / 100) ∧
      (69 / 100 < μ true false false true ∧ μ true false false true < 71 / 100) ∧
      (53 / 1000 < μ false false false true ∧ μ false false false true < 55 / 1000) ∧
      μ true true true true < μ false true true true ∧
      μ false true false true < μ true false false true := by
  obtain ⟨_, u₁, v₁, w₁, _, _, hu₁, hv₁, hw₁, hw₁_lt1, huv₁,
    huL, huU, hvL, hvU, hwL, hwU, _, _, _, hclass, _, _⟩ := table_row1_abc_classification
  have hfix : IsTIFixedPoint 2 (1 / 10) 2 2 1 u₁ v₁ w₁ :=
    (hclass u₁ v₁ w₁ hu₁ hv₁ hw₁).mpr (Or.inr (Or.inl rfl))
  refine ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hw₁_lt1, huv₁, hfix, ?_⟩
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondProb_eq, edgeCondWeight_eq,
    channelLikelihood_eq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  set D₁ := 1 / 10 * w₁ ^ 2 + 2 * u₁ * w₁ + 1 / 10 * u₁ ^ 2
  set D₂ := 1 / 10 * v₁ * w₁ + w₁ + u₁ * v₁ + 1 / 10 * u₁
  have hD₁L : 1 / 10 * (19 / 2000 : ℝ) ^ 2 + 2 * (47 / 2000) * (19 / 2000) +
      1 / 10 * (47 / 2000) ^ 2 ≤ D₁ := by simp only [D₁]; nlinarith only [huL, hwL]
  have hD₁U : D₁ ≤ 1 / 10 * (6 / 625 : ℝ) ^ 2 + 2 * (59 / 2500) * (6 / 625) +
      1 / 10 * (59 / 2500) ^ 2 := by simp only [D₁]; nlinarith only [hu₁, hw₁, huU, hwU]
  have hD₂L : 1 / 10 * (814 / 625 : ℝ) * (19 / 2000) + (19 / 2000) +
      (47 / 2000) * (814 / 625) + 1 / 10 * (47 / 2000) ≤ D₂ := by
    simp only [D₂]; nlinarith only [huL, hvL, hwL]
  have hD₂U : D₂ ≤ 1 / 10 * (521 / 400 : ℝ) * (6 / 625) + (6 / 625) +
      (59 / 2500) * (521 / 400) + 1 / 10 * (59 / 2500) := by
    simp only [D₂]; nlinarith only [hu₁, hv₁, hw₁, huU, hvU, hwU]
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have h1 := div_bounds_of_box_table (1 / 10 * w₁ ^ 2) (17 / 1000) (19 / 1000)
    (1 / 10 * (19 / 2000) ^ 2) (1 / 10 * (6 / 625) ^ 2)
    hD₁ (by nlinarith only [hwL]) (by nlinarith only [hw₁, hwU]) hD₁L hD₁U
  have h2 := div_bounds_of_box_table (u₁ * w₁) (43 / 100) (45 / 100)
    (47 / 2000 * (19 / 2000)) (59 / 2500 * (6 / 625))
    hD₁ (by nlinarith only [huL, hwL]) (by nlinarith only [hu₁, hw₁, huU, hwU]) hD₁L hD₁U
  have h4 := div_bounds_of_box_table (1 / 10 * u₁ ^ 2) (106 / 1000) (110 / 1000)
    (1 / 10 * (47 / 2000) ^ 2) (1 / 10 * (59 / 2500) ^ 2)
    hD₁ (by nlinarith only [huL]) (by nlinarith only [hu₁, huU]) hD₁L hD₁U
  have h5 := div_bounds_of_box_table (1 / 10 * v₁ * w₁) (28 / 1000) (29 / 1000)
    (1 / 10 * (814 / 625) * (19 / 2000)) (1 / 10 * (521 / 400) * (6 / 625))
    hD₂ (by nlinarith only [hvL, hwL]) (by nlinarith only [hv₁, hw₁, hvU, hwU]) hD₂L hD₂U
  have h6 := div_bounds_of_box_table w₁ (21 / 100) (22 / 100) (19 / 2000) (6 / 625)
    hD₂ hwL hwU hD₂L hD₂U
  have h7 := div_bounds_of_box_table (u₁ * v₁) (69 / 100) (71 / 100)
    (47 / 2000 * (814 / 625)) (59 / 2500 * (521 / 400))
    hD₂ (by nlinarith only [huL, hvL]) (by nlinarith only [hu₁, hv₁, huU, hvU]) hD₂L hD₂U
  have h8 := div_bounds_of_box_table (1 / 10 * u₁) (53 / 1000) (55 / 1000)
    (1 / 10 * (47 / 2000)) (1 / 10 * (59 / 2500))
    hD₂ (by linarith only [huL]) (by linarith only [huU]) hD₂L hD₂U
  have adj : ∀ {a b x y : ℝ}, x = y → (a < y ∧ y < b) → (a < x ∧ x < b) := by
    rintro a b x y rfl h; exact h
  have adj_lt : ∀ {x x' y y' : ℝ}, x = x' → y = y' → x' < y' → x < y := by
    rintro x x' y y' rfl rfl h; exact h
  refine ⟨adj (by simp only [D₁]; ring) h1, adj (by simp only [D₁]; ring) h2,
    adj (by simp only [D₁]; ring) h2, adj (by simp only [D₁]; ring) h4,
    adj (by simp only [D₂]; ring) h5, adj (by simp only [D₂]; ring) h6,
    adj (by simp only [D₂]; ring) h7, adj (by simp only [D₂]; ring) h8,
    adj_lt (by simp only [D₁]; ring) (by simp only [D₁]; ring)
      (lt_trans h1.2 (lt_trans (by norm_num) h2.1)),
    adj_lt (by simp only [D₂]; ring) (by simp only [D₂]; ring)
      (lt_trans h6.2 (lt_trans (by norm_num) h7.1))⟩

/-- **Subsection 4.3 numerical-table counterexample (lines 567–583)**:
the printed 10-digit decimal triples `(1.268048128, 1.268048128, 1)` and
`(0.2005870619, 1.263964993, 0.6570348177)` in the $(k, \theta, a) = (2, 0.1, 2)$ block fail to
satisfy either `IsRootTIFixedPoint 2 (1/10) 2` or `IsScaledRootTIFixedPoint (1/10)
  (Real.sqrt 2)`. -/
theorem erratum_sec4_table_coords :
    ¬ IsRootTIFixedPoint 2 (1 / 10) 2 (1268048128 / 10 ^ 9) (1268048128 / 10 ^ 9) 1 ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) (Real.sqrt 2)
        (1268048128 / 10 ^ 9) (1268048128 / 10 ^ 9) 1 ∧
    ¬ IsRootTIFixedPoint 2 (1 / 10) 2
        (2005870619 / 10 ^ 10) (1263964993 / 10 ^ 9) (6570348177 / 10 ^ 10) ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) (Real.sqrt 2)
        (2005870619 / 10 ^ 10) (1263964993 / 10 ^ 9) (6570348177 / 10 ^ 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, _, _⟩; rw [tiDenom_def] at h1; norm_num at h1
  · rintro ⟨h1, _, _⟩
    have hsq := congrArg (· ^ 2) h1
    rw [mul_pow, Real.sq_sqrt (by norm_num), tiDenom_def] at hsq
    norm_num at hsq
  · rintro ⟨_, _, h3⟩; rw [tiDenom_def] at h3; norm_num at h3
  · rintro ⟨_, _, h3⟩; rw [tiDenom_def] at h3; norm_num at h3

private lemma not_root_and_scaled_of_h3 {θ a x y z : ℝ} {Q : Prop}
    (h3 : z ≠ (1 + θ⁻¹ * x ^ 2 + θ * y ^ 2 + z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2))
    (hq : Q) :
    ¬ IsRootTIFixedPoint 2 θ a x y z ∧
      ¬ IsScaledRootTIFixedPoint θ (Real.sqrt a) x y z ∧ Q := by
  rw [isRootTIFixedPoint_k2_iff_scaled, isScaledRootTIFixedPoint_def, isScaledRootTIFixedPoint_def]
  exact ⟨fun ⟨_, _, hz⟩ ↦ h3 hz, fun ⟨_, _, hz⟩ ↦ h3 hz, hq⟩

private lemma not_root_and_scaled_one_of_h3 {θ x y z : ℝ} {Q : Prop}
    (h3 : z ≠ (1 + θ⁻¹ * x ^ 2 + θ * y ^ 2 + z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2))
    (hq : Q) :
    ¬ IsRootTIFixedPoint 2 θ 1 x y z ∧ ¬ IsScaledRootTIFixedPoint θ 1 x y z ∧ Q := by
  rw [isRootTIFixedPoint_k2_iff_scaled, isScaledRootTIFixedPoint_def]
  exact ⟨fun ⟨_, _, hz⟩ ↦ h3 hz, fun ⟨_, _, hz⟩ ↦ h3 hz, hq⟩

private lemma not_root_and_scaled_diag {θ a x : ℝ} (ha : 0 ≤ a)
    (h1 : x ≠ a * ((θ + x ^ 2 + x ^ 2 + θ⁻¹ * 1 ^ 2) / tiDenom θ (x ^ 2) (x ^ 2) (1 ^ 2)))
    (h2 : x ^ 2 ≠ a * ((θ + x ^ 2 + x ^ 2 + θ⁻¹ * 1 ^ 2) / tiDenom θ (x ^ 2) (x ^ 2) (1 ^ 2)) ^ 2) :
    ¬ IsRootTIFixedPoint 2 θ a x x 1 ∧
      ¬ IsScaledRootTIFixedPoint θ (Real.sqrt a) x x 1 := by
  rw [isRootTIFixedPoint_k2_iff_scaled, isScaledRootTIFixedPoint_def, isScaledRootTIFixedPoint_def]
  refine ⟨fun ⟨hx, _, _⟩ ↦ h1 hx, fun ⟨hx, _, _⟩ ↦ h2 ?_⟩
  have hsq := congrArg (· ^ 2) hx
  rwa [mul_pow, Real.sq_sqrt ha] at hsq

/-- **Subsection 4.3 numerical-table counterexample (remaining printed 10-digit triples,
lines 569–582)**: all seven remaining printed decimal triples in Rows 1, 2, 3, and 5 fail
to satisfy exact fixed-point equality for either `IsRootTIFixedPoint` or
`IsScaledRootTIFixedPoint`. -/
theorem erratum_sec4_table_coords_extra :
    ¬ IsRootTIFixedPoint 2 (1 / 10) 2
        (1923741268 / 10 ^ 7) (3052913735 / 10 ^ 9) (1521989357 / 10 ^ 7) ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) (Real.sqrt 2)
        (1923741268 / 10 ^ 7) (3052913735 / 10 ^ 9) (1521989357 / 10 ^ 7) ∧
    ¬ IsRootTIFixedPoint 2 (1 / 10) (1 / 2)
        (7886136007 / 10 ^ 10) (7886136007 / 10 ^ 10) 1 ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) (Real.sqrt (1 / 2))
        (7886136007 / 10 ^ 10) (7886136007 / 10 ^ 10) 1 ∧
    ¬ IsRootTIFixedPoint 2 (1 / 10) (1 / 2)
        (5198204231 / 10 ^ 12) (7911611517 / 10 ^ 10) (1586966909 / 10 ^ 10) ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) (Real.sqrt (1 / 2))
        (5198204231 / 10 ^ 12) (7911611517 / 10 ^ 10) (1586966909 / 10 ^ 10) ∧
    ¬ IsRootTIFixedPoint 2 (1 / 10) (1 / 2)
        (4985366406 / 10 ^ 8) (3275559308 / 10 ^ 10) (6301328616 / 10 ^ 8) ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) (Real.sqrt (1 / 2))
        (4985366406 / 10 ^ 8) (3275559308 / 10 ^ 10) (6301328616 / 10 ^ 8) ∧
    ¬ IsRootTIFixedPoint 2 (1 / 10) 1
        (1010204092 / 10 ^ 10) 1 (1010204092 / 10 ^ 10) ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) 1
        (1010204092 / 10 ^ 10) 1 (1010204092 / 10 ^ 10) ∧
    ¬ IsRootTIFixedPoint 2 (1 / 10) 1
        (9898989796 / 10 ^ 8) 1 (9898989796 / 10 ^ 8) ∧
    ¬ IsScaledRootTIFixedPoint (1 / 10) 1
        (9898989796 / 10 ^ 8) 1 (9898989796 / 10 ^ 8) ∧
    ¬ IsRootTIFixedPoint 2 (13 / 10) (1 / 2)
        (5376526550 / 10 ^ 10) (5376526550 / 10 ^ 10) 1 ∧
    ¬ IsScaledRootTIFixedPoint (13 / 10) (Real.sqrt (1 / 2))
        (5376526550 / 10 ^ 10) (5376526550 / 10 ^ 10) 1 := by
  refine not_root_and_scaled_of_h3 (by rw [tiDenom_def]; norm_num) ?_
  have r2a := @not_root_and_scaled_diag (1 / 10) (1 / 2) (7886136007 / 10 ^ 10)
    (by norm_num) (by rw [tiDenom_def]; norm_num) (by rw [tiDenom_def]; norm_num)
  refine ⟨r2a.1, r2a.2, ?_⟩
  refine not_root_and_scaled_of_h3 (by rw [tiDenom_def]; norm_num) ?_
  refine not_root_and_scaled_of_h3 (by rw [tiDenom_def]; norm_num) ?_
  refine not_root_and_scaled_one_of_h3 (by rw [tiDenom_def]; norm_num) ?_
  refine not_root_and_scaled_one_of_h3 (by rw [tiDenom_def]; norm_num) ?_
  exact not_root_and_scaled_diag (by norm_num)
    (by rw [tiDenom_def]; norm_num) (by rw [tiDenom_def]; norm_num)

end SGMMultiplicityPosteriorAndCounterexample

end Papers.arxiv_2504_13927
