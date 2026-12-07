module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.CosmologyEquations
public import Papers.arxiv_2502_03256.PhaseSpaceAttractor

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Model 7: Parameter-Free Singular-Denominator Creation Rate

Formalization of Section 3.7 (`\label{model-7}`, lines 891–946) and Table 7
(`\label{seventh-table}`, lines 788–819) of Halder, de Haro, Pan, Saha, and Chakraborty (*Matter
Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`), governed by
`Γ = -((4 * H₀² + 5 * H²) / (2 * H * (H² - H₀²))) * Hdot`.

## Main declarations

* `model7Denom` (`model7Denom_def`), `model7RHS` (`model7RHS_def`), `model7RegPos`
  (`model7RegPos_def`), `model7RegNeg` (`model7RegNeg_def`), `model7Decel` (`model7Decel_def`),
  `model7_quad_eq`, `model7_quad_pos`, `model7_autonomous_reduction`: singular denominator, Eqs.
  (`\ref{DS-7}`)–(`\ref{RG2-DS-7}`), and FLRW reduction under standard Lean axioms.
* `model7PosDomain` (`model7PosDomain_def`), `model7NegDomain` (`model7NegDomain_def`),
  `contDiff_model7RegPos`/`Neg`, `unitSquare_positivelyInvariant_model7RegPos`/`Neg`,
  `existsUnique_globalForward_model7RegPos`/`Neg`: subdomains, regularity, and invariance.
* `model7S₁`–`model7S₇` (`model7S₁_def`, `model7S₂_def`, `model7S₃_def`, `model7S₄_def`,
  `model7S₅_def`, `model7S₆_def`, `model7S₇_def`), `model7RegPos_eq_zero_iff_of_mem_unitSquare`,
  `model7_table7_decel_values`, `model7_table7_densities`: Table 7 equilibria and parameters.
* `hasFDerivAt_model7RegPos`/`Neg`, `model7_jacobian_S₁`–`S₇`, and stability / physical-domain
  instability theorems for `S₁`–`S₇` across all `w` regimes.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. System Definitions, Singular Curve, Deceleration, and Autonomous Reduction -/

/-- Singular denominator `D(x, z) = 4(1 - 2z) + (5 - 10z + 9z²)x` of the unregularized system. -/
def model7Denom (p : ℝ × ℝ) : ℝ :=
  4 * (1 - 2 * p.2) + (5 - 10 * p.2 + 9 * p.2 ^ 2) * p.1
theorem model7Denom_def : model7Denom = fun p : ℝ × ℝ ↦
    4 * (1 - 2 * p.2) + (5 - 10 * p.2 + 9 * p.2 ^ 2) * p.1 := by rfl
theorem model7Denom_apply (p : ℝ × ℝ) :
    model7Denom p = 4 * (1 - 2 * p.2) + (5 - 10 * p.2 + 9 * p.2 ^ 2) * p.1 := by rfl

/-- Unregularized autonomous vector field (`\ref{DS-7}`, singular along `model7Denom p = 0`). -/
noncomputable def model7RHS (w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2) / model7Denom p,
    6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1)) / model7Denom p)
theorem model7RHS_def (w : ℝ) : model7RHS w = fun p : ℝ × ℝ ↦
    (3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2) / model7Denom p,
      6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1)) / model7Denom p) := by rfl
@[simp] theorem model7RHS_apply (w : ℝ) (p : ℝ × ℝ) : model7RHS w p =
    (3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2) / model7Denom p,
      6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1)) / model7Denom p) := by rfl

/-- Positive-denominator regularized vector field (`\ref{RG1-DS-7}`, `dN = D dτ`). -/
def model7RegPos (w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2),
    6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1)))
theorem model7RegPos_def (w : ℝ) : model7RegPos w = fun p : ℝ × ℝ ↦
    (3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2),
      6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1))) := by rfl
@[simp] theorem model7RegPos_apply (w : ℝ) (p : ℝ × ℝ) : model7RegPos w p =
    (3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2),
      6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1))) := by rfl

/-- Negative-denominator regularized vector field (`\ref{RG2-DS-7}`, `dN = -D dτ`). -/
def model7RegNeg (w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := -(model7RegPos w p)
theorem model7RegNeg_def (w : ℝ) :
    model7RegNeg w = fun p : ℝ × ℝ ↦ -(model7RegPos w p) := by rfl
theorem model7RegNeg_eq_neg_pos (w : ℝ) (p : ℝ × ℝ) :
    model7RegNeg w p = -(model7RegPos w p) := by rfl
@[simp] theorem model7RegNeg_apply (w : ℝ) (p : ℝ × ℝ) : model7RegNeg w p =
    (-(3 * p.1 * (1 - p.1) * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2)),
      -(6 * p.2 * (1 - p.2) * (1 - 2 * p.2) * (1 + w * (1 - p.1)))) := by rfl

/-- Deceleration parameter `q` in `(x, z)` coordinates for the singular creation rate. -/
noncomputable def model7Decel (w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * (1 - 2 * p.2) - (5 - 10 * p.2 + 9 * p.2 ^ 2) * p.1 + 6 * w * (1 - p.1) * (1 - 2 * p.2)) /
    model7Denom p
theorem model7Decel_def (w : ℝ) : model7Decel w = fun p : ℝ × ℝ ↦
    (2 * (1 - 2 * p.2) - (5 - 10 * p.2 + 9 * p.2 ^ 2) * p.1 +
      6 * w * (1 - p.1) * (1 - 2 * p.2)) / model7Denom p := by rfl
@[simp] theorem model7Decel_apply (w : ℝ) (p : ℝ × ℝ) : model7Decel w p =
    (2 * (1 - 2 * p.2) - (5 - 10 * p.2 + 9 * p.2 ^ 2) * p.1 +
      6 * w * (1 - p.1) * (1 - 2 * p.2)) / model7Denom p := by rfl

theorem model7RHS_eq_inv_mul_model7RegPos {w : ℝ} {p : ℝ × ℝ} (hD : model7Denom p ≠ 0) :
    model7RHS w p = (model7Denom p)⁻¹ • model7RegPos w p := by
  ext <;> simp only [model7RHS_apply, model7RegPos_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hD]
theorem model7RHS_eq_neg_inv_mul_model7RegNeg {w : ℝ} {p : ℝ × ℝ} (hD : model7Denom p ≠ 0) :
    model7RHS w p = (-(model7Denom p)⁻¹) • model7RegNeg w p := by
  rw [model7RHS_eq_inv_mul_model7RegPos hD, model7RegNeg_eq_neg_pos, smul_neg, neg_smul, neg_neg]
theorem model7_quad_eq (z : ℝ) : 5 - 10 * z + 9 * z ^ 2 = 5 * (1 - z) ^ 2 + 4 * z ^ 2 := by ring
theorem model7_quad_pos (z : ℝ) : 0 < 5 - 10 * z + 9 * z ^ 2 := by
  linarith [sq_nonneg (z - 5 / 9)]
theorem model7_denom_eq_of_eq (w x z : ℝ) :
    model7Denom (x, z) = 9 * (1 - z) ^ 2 * (1 + w * (1 - x)) -
      (1 - x) * (5 + 9 * w * (1 - z) ^ 2 - 10 * z + 9 * z ^ 2) := by
  rw [model7Denom_apply]; ring

/-- Reduction of flat two-fluid FLRW cosmology with
`Γ = -((4 * H₀² + 5 * H²) / (2 * H * (H² - H₀²))) * Hdot` to `model7RHS`, `model7Decel`, and
effective dark-matter equation of state. -/
theorem model7_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (hH2 : (ad t / a t) ^ 2 - H₀ ^ 2 ≠ 0)
    (hden : model7Denom (dimlessX κ (ρ_dm t) (ad t / a t), dimlessZ H₀ (ad t / a t)) ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 -
      (-((4 * H₀ ^ 2 + 5 * (ad t / a t) ^ 2) /
        (2 * (ad t / a t) * ((ad t / a t) ^ 2 - H₀ ^ 2))) *
        ((add t * a t - ad t * ad t) / a t ^ 2)) / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure
        (-((4 * H₀ ^ 2 + 5 * (ad t / a t) ^ 2) /
          (2 * (ad t / a t) * ((ad t / a t) ^ 2 - H₀ ^ 2))) *
          ((add t * a t - ad t * ad t) / a t ^ 2))
        (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let Γ : ℝ := -((4 * H₀ ^ 2 + 5 * H t ^ 2) / (2 * H t * (H t ^ 2 - H₀ ^ 2))) * Hdot
    HasDerivAt x (H t * (model7RHS w (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model7RHS w (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model7Decel w (x t, z t) ∧
    effectiveDMEoS Γ (H t) =
      -((5 - 10 * z t + 9 * z t ^ 2) * (1 + w * (1 - x t)) / model7Denom (x t, z t)) := by
  intro H Hdot x z Γ
  obtain ⟨hx', hz'⟩ := autonomous_ode_reduction (Γ := fun _ ↦ Γ)
    ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  have hq := decelerationParam_two_fluid (Γ := Γ) hH hH₀ hsum hfried1 hfried2
  obtain ⟨hz_ne_one, hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀
  dsimp only [H, Hdot, x, z] at hx' hz' hq hz_ne_one hHz ⊢
  let Ht := ad t / a t; let Hd := (add t * a t - ad t * ad t) / a t ^ 2
  let xt := dimlessX κ (ρ_dm t) Ht; let zt := dimlessZ H₀ Ht; let r := Hd / Ht ^ 2
  have hden' : model7Denom (xt, zt) ≠ 0 := hden
  have hz1 : 1 - zt ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have hz0 : zt ≠ 0 := by dsimp [zt]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have h12z : 1 - 2 * zt ≠ 0 := fun hzero ↦ hH2 <| by
    change Ht ^ 2 - H₀ ^ 2 = 0; rw [show Ht = H₀ * (1 - zt) / zt from hHz]
    field_simp [hz0]; have hm := mul_eq_zero_of_right (H₀ ^ 2) hzero; linarith
  have hΓ_div : Γ / Ht = -((5 - 10 * zt + 9 * zt ^ 2) / (2 * (1 - 2 * zt))) * r := by
    have hc : (4 * H₀ ^ 2 + 5 * Ht ^ 2) / (2 * (Ht ^ 2 - H₀ ^ 2)) =
        (5 - 10 * zt + 9 * zt ^ 2) / (2 * (1 - 2 * zt)) := by
      rw [show Ht = H₀ * (1 - zt) / zt from hHz]; field_simp [hH₀, hz0, h12z]; ring
    rw [← hc]; change (-((4 * H₀ ^ 2 + 5 * Ht ^ 2) / (2 * Ht * (Ht ^ 2 - H₀ ^ 2))) * Hd) / Ht =
      -((4 * H₀ ^ 2 + 5 * Ht ^ 2) / (2 * (Ht ^ 2 - H₀ ^ 2))) * (Hd / Ht ^ 2)
    have hHt : Ht ≠ 0 := hH; have hHt2 : Ht ^ 2 - H₀ ^ 2 ≠ 0 := hH2; field_simp [hHt, hHt2]
  have hr_val : r = -(6 * (1 - 2 * zt) * (1 + w * (1 - xt))) / model7Denom (xt, zt) := by
    have hq' := hq; rw [decelerationParam_def] at hq'
    change -1 - r = (1 + 3 * w * (1 - xt) - Γ * xt * zt / ((1 - zt) * H₀)) / 2 at hq'
    rw [show Γ * xt * zt / ((1 - zt) * H₀) = (Γ / Ht) * xt from by
      rw [show Ht = H₀ * (1 - zt) / zt from hHz]; field_simp [hH₀, hz1, hz0], hΓ_div] at hq'
    have hmul := congrArg (4 * (1 - 2 * zt) * ·) hq'
    rw [show 4 * (1 - 2 * zt) * ((1 + 3 * w * (1 - xt) -
        -((5 - 10 * zt + 9 * zt ^ 2) / (2 * (1 - 2 * zt))) * r * xt) / 2) =
        2 * (1 - 2 * zt) * (1 + 3 * w * (1 - xt)) + (5 - 10 * zt + 9 * zt ^ 2) * xt * r by
      field_simp [h12z]; ring] at hmul
    rw [eq_div_iff hden', model7Denom_apply]; dsimp only; linarith
  have hΓH_val : Γ / Ht =
      3 * (5 - 10 * zt + 9 * zt ^ 2) * (1 + w * (1 - xt)) / model7Denom (xt, zt) := by
    rw [hΓ_div, hr_val, eq_div_iff hden', mul_assoc, div_mul_cancel₀ _ hden',
      show -((5 - 10 * zt + 9 * zt ^ 2) / (2 * (1 - 2 * zt))) *
          -(6 * (1 - 2 * zt) * (1 + w * (1 - xt))) =
        ((5 - 10 * zt + 9 * zt ^ 2) / (2 * (1 - 2 * zt)) * (2 * (1 - 2 * zt))) *
          (3 * (1 + w * (1 - xt))) by ring,
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h12z)]; ring
  refine ⟨hx'.congr_deriv ?_, hz'.congr_deriv ?_, ?_, ?_⟩
  · change Ht * (xt * (1 - xt) * (3 * w + Γ / Ht)) = Ht * (model7RHS w (xt, zt)).1
    rw [model7RHS_apply, hΓH_val]; field_simp [hden']; rw [model7Denom_apply]; dsimp only; ring
  · change Ht * ((3 / 2) * zt * (1 - zt) * (1 + w * (1 - xt) - Γ * xt / (3 * Ht))) =
      Ht * (model7RHS w (xt, zt)).2
    rw [show Γ * xt / (3 * Ht) = (Γ / Ht) * xt / 3 by ring, hΓH_val, model7RHS_apply]
    field_simp [hden']; rw [model7Denom_apply]; dsimp only; ring
  · rw [decelerationParam_def]; change -1 - r = model7Decel w (xt, zt)
    rw [hr_val, model7Decel_apply]; field_simp [hden']; rw [model7Denom_apply]; dsimp only; ring
  · rw [effectiveDMEoS_def]; change -(Γ / (3 * Ht)) = _
    rw [show Γ / (3 * Ht) = (Γ / Ht) / 3 by ring, hΓH_val]; ring

/-! ### 2. Subdomains, Smoothness, Positive Invariance, and Global Solutions -/

/-- Positive-denominator physical subdomain `{p ∈ unitSquare | 0 < model7Denom p}`. -/
def model7PosDomain : Set (ℝ × ℝ) := {p ∈ unitSquare | 0 < model7Denom p}
theorem model7PosDomain_def : model7PosDomain = {p ∈ unitSquare | 0 < model7Denom p} := by rfl
@[simp] theorem mem_model7PosDomain_iff {p : ℝ × ℝ} :
    p ∈ model7PosDomain ↔ p ∈ unitSquare ∧ 0 < model7Denom p := by rfl

/-- Negative-denominator physical subdomain `{p ∈ unitSquare | model7Denom p < 0}`. -/
def model7NegDomain : Set (ℝ × ℝ) := {p ∈ unitSquare | model7Denom p < 0}
theorem model7NegDomain_def : model7NegDomain = {p ∈ unitSquare | model7Denom p < 0} := by rfl
@[simp] theorem mem_model7NegDomain_iff {p : ℝ × ℝ} :
    p ∈ model7NegDomain ↔ p ∈ unitSquare ∧ model7Denom p < 0 := by rfl

theorem contDiff_model7RegPos (w : ℝ) : ContDiff ℝ 1 (model7RegPos w) := by
  rw [model7RegPos_def]; fun_prop
theorem contDiff_model7RegNeg (w : ℝ) : ContDiff ℝ 1 (model7RegNeg w) := by
  rw [model7RegNeg_def]; exact (contDiff_model7RegPos w).neg
theorem locallyLipschitzOn_model7RegPos (w : ℝ) : LocallyLipschitzOn univ (model7RegPos w) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_model7RegPos w)
theorem locallyLipschitzOn_model7RegNeg (w : ℝ) : LocallyLipschitzOn univ (model7RegNeg w) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_model7RegNeg w)

private lemma m7_pos_fst (w : ℝ) (p : ℝ × ℝ) : (model7RegPos w p).1 =
    p.1 * (1 - p.1) * (3 * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2)) := by
  rw [model7RegPos_apply]; ring
private lemma m7_pos_snd (w : ℝ) (p : ℝ × ℝ) :
    (model7RegPos w p).2 = p.2 * (1 - p.2) * (6 * (1 - 2 * p.2) * (1 + w * (1 - p.1))) := by
  rw [model7RegPos_apply]; ring
private lemma m7_neg_fst (w : ℝ) (p : ℝ × ℝ) : (model7RegNeg w p).1 =
    p.1 * (1 - p.1) * (-(3 * (5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2))) := by
  rw [model7RegNeg_eq_neg_pos, Prod.fst_neg, m7_pos_fst]; ring
private lemma m7_neg_snd (w : ℝ) (p : ℝ × ℝ) :
    (model7RegNeg w p).2 = p.2 * (1 - p.2) * (-(6 * (1 - 2 * p.2) * (1 + w * (1 - p.1)))) := by
  rw [model7RegNeg_eq_neg_pos, Prod.snd_neg, m7_pos_snd]; ring

theorem unitSquare_positivelyInvariant_model7RegPos (w : ℝ) :
    ODE.IsPositivelyInvariant (model7RegPos w) unitSquare :=
  unitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (m7_pos_fst w) (m7_pos_snd w)
theorem interiorUnitSquare_positivelyInvariant_model7RegPos (w : ℝ) :
    ODE.IsPositivelyInvariant (model7RegPos w) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (m7_pos_fst w) (m7_pos_snd w)
theorem unitSquare_positivelyInvariant_model7RegNeg (w : ℝ) :
    ODE.IsPositivelyInvariant (model7RegNeg w) unitSquare :=
  unitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (m7_neg_fst w) (m7_neg_snd w)
theorem interiorUnitSquare_positivelyInvariant_model7RegNeg (w : ℝ) :
    ODE.IsPositivelyInvariant (model7RegNeg w) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (m7_neg_fst w) (m7_neg_snd w)

theorem existsUnique_globalForward_model7RegPos (w : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model7RegPos w) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧ ∀ δ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (model7RegPos w) univ p₀ δ → EqOn δ sol (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model7RegPos w)
    (by fun_prop) (by fun_prop) (m7_pos_fst w) (m7_pos_snd w) hp₀
theorem existsUnique_globalForward_model7RegNeg (w : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model7RegNeg w) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧ ∀ δ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (model7RegNeg w) univ p₀ δ → EqOn δ sol (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model7RegNeg w)
    (by fun_prop) (by fun_prop) (m7_neg_fst w) (m7_neg_snd w) hp₀

/-! ### 3. Table 7 Equilibria `S₁`–`S₇`, Classification, and Cosmological Parameters -/

/-- Critical point `S₁ = (0, 0)` (second-fluid dominated, positive-denominator domain). -/
def model7S₁ : ℝ × ℝ := (0, 0)
theorem model7S₁_def : model7S₁ = (0, 0) := by rfl
/-- Critical point `S₂ = (1, 0)` (dark-matter dominated, positive-denominator domain). -/
def model7S₂ : ℝ × ℝ := (1, 0)
theorem model7S₂_def : model7S₂ = (1, 0) := by rfl
/-- Critical point `S₃ = (1, 1 / 2)` (dark-matter dominated de Sitter equilibrium). -/
noncomputable def model7S₃ : ℝ × ℝ := (1, 1 / 2)
theorem model7S₃_def : model7S₃ = (1, 1 / 2) := by rfl
/-- Critical point `S₄ = (0, 1)` (second-fluid dominated, negative-denominator domain). -/
def model7S₄ : ℝ × ℝ := (0, 1)
theorem model7S₄_def : model7S₄ = (0, 1) := by rfl
/-- Critical line `S₅(z) = (0, z)` (`w = -1`, `z ≠ 1 / 2`). -/
def model7S₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model7S₅_def : model7S₅ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model7S₅_apply (z : ℝ) : model7S₅ z = (0, z) := by rfl
/-- Critical line `S₆(x) = (x, 1 / 2)` (`w = -1`, `x ≠ 0`). -/
noncomputable def model7S₆ (x : ℝ) : ℝ × ℝ := (x, 1 / 2)
theorem model7S₆_def : model7S₆ = fun x : ℝ ↦ (x, 1 / 2) := by rfl
@[simp] theorem model7S₆_apply (x : ℝ) : model7S₆ x = (x, 1 / 2) := by rfl
/-- Critical line `S₇(x) = (x, 0)` (`w = -5 / 9`, accelerating scaling line). -/
def model7S₇ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model7S₇_def : model7S₇ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model7S₇_apply (x : ℝ) : model7S₇ x = (x, 0) := by rfl

theorem model7Denom_at_equilibria (x z : ℝ) :
    model7Denom model7S₁ = 4 ∧ model7Denom model7S₂ = 9 ∧ model7Denom model7S₃ = 9 / 4 ∧
    model7Denom model7S₄ = -4 ∧ model7Denom (model7S₅ z) = 4 * (1 - 2 * z) ∧
    model7Denom (model7S₆ x) = 9 * x / 4 ∧ model7Denom (model7S₇ x) = 4 + 5 * x := by
  simp only [model7Denom_apply, model7S₁_def, model7S₂_def, model7S₃_def, model7S₄_def,
    model7S₅_apply, model7S₆_apply, model7S₇_apply]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by ring, by ring, by ring⟩

theorem model7S₁_mem_posDomain : model7S₁ ∈ model7PosDomain :=
  ⟨by simp [model7S₁_def], by rw [model7S₁_def, model7Denom_apply]; norm_num⟩
theorem model7S₂_mem_posDomain : model7S₂ ∈ model7PosDomain :=
  ⟨by simp [model7S₂_def], by rw [model7S₂_def, model7Denom_apply]; norm_num⟩
theorem model7S₃_mem_posDomain : model7S₃ ∈ model7PosDomain :=
  ⟨by simp [model7S₃_def]; norm_num, by rw [model7S₃_def, model7Denom_apply]; norm_num⟩
theorem model7S₄_mem_negDomain : model7S₄ ∈ model7NegDomain :=
  ⟨by simp [model7S₄_def], by rw [model7S₄_def, model7Denom_apply]; norm_num⟩
theorem model7S₅_mem_posDomain {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1 / 2) :
    model7S₅ z ∈ model7PosDomain :=
  ⟨by simp [hz0, show z ≤ 1 by linarith], by rw [model7S₅_apply, model7Denom_apply]; linarith⟩
theorem model7S₅_mem_negDomain {z : ℝ} (hz0 : 1 / 2 < z) (hz1 : z ≤ 1) :
    model7S₅ z ∈ model7NegDomain :=
  ⟨by simp [show 0 ≤ z by linarith, hz1], by rw [model7S₅_apply, model7Denom_apply]; linarith⟩
theorem model7S₆_mem_posDomain {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    model7S₆ x ∈ model7PosDomain :=
  ⟨by simp [hx0.le, hx1]; norm_num, by rw [model7S₆_apply, model7Denom_apply]; dsimp; linarith⟩
theorem model7S₇_mem_posDomain {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    model7S₇ x ∈ model7PosDomain :=
  ⟨by simp [hx0, hx1], by rw [model7S₇_apply, model7Denom_apply]; dsimp; linarith⟩

theorem model7RegPos_S₁ (w : ℝ) : model7RegPos w model7S₁ = 0 := by simp [model7S₁_def]
theorem model7RegPos_S₂ (w : ℝ) : model7RegPos w model7S₂ = 0 := by simp [model7S₂_def]
theorem model7RegPos_S₃ (w : ℝ) : model7RegPos w model7S₃ = 0 := by
  ext <;> simp [model7S₃_def]
theorem model7RegPos_S₄ (w : ℝ) : model7RegPos w model7S₄ = 0 := by simp [model7S₄_def]
theorem model7RegNeg_S₄ (w : ℝ) : model7RegNeg w model7S₄ = 0 := by simp [model7S₄_def]
theorem model7RegPos_S₅ (z : ℝ) : model7RegPos (-1) (model7S₅ z) = 0 := by ext <;> simp
theorem model7RegNeg_S₅ (z : ℝ) : model7RegNeg (-1) (model7S₅ z) = 0 := by ext <;> simp
theorem model7RegPos_S₆ (x : ℝ) : model7RegPos (-1) (model7S₆ x) = 0 := by
  ext <;> simp only [model7RegPos_apply, model7S₆_apply, Prod.fst_zero, Prod.snd_zero] <;> ring
theorem model7RegPos_S₇ (x : ℝ) : model7RegPos (-(5 / 9)) (model7S₇ x) = 0 := by
  ext <;> simp only [model7RegPos_apply, model7S₇_apply, Prod.fst_zero, Prod.snd_zero] <;> ring
theorem model7RegNeg_eq_zero_iff (w : ℝ) (p : ℝ × ℝ) :
    model7RegNeg w p = 0 ↔ model7RegPos w p = 0 := by
  rw [model7RegNeg_eq_neg_pos, neg_eq_zero]

private lemma m7_z_poly_zero_iff {z : ℝ} :
    6 * z * (1 - z) * (1 - 2 * z) = 0 ↔ z = 0 ∨ z = 1 ∨ z = 1 / 2 := by
  refine ⟨fun hz ↦ ?_, by rintro (rfl | rfl | rfl) <;> ring⟩
  rcases mul_eq_zero.mp hz with hzz | h12z
  · rcases mul_eq_zero.mp hzz with hz6 | hz1
    · exact Or.inl ((mul_eq_zero.mp hz6).resolve_left (by norm_num))
    · exact Or.inr (Or.inl (sub_eq_zero.mp hz1).symm)
  · exact Or.inr (Or.inr (by linarith))

/-- Complete equilibrium classification of `model7RegPos w` on `unitSquare`, explicitly isolating
points lying on the singular curve `model7Denom p = 0`. -/
theorem model7RegPos_eq_zero_iff_of_mem_unitSquare {w : ℝ} {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    model7RegPos w p = 0 ↔
      p = model7S₁ ∨ p = model7S₂ ∨ p = model7S₃ ∨ p = model7S₄ ∨
        (w = -1 ∧ (p = model7S₅ p.2 ∨ p = model7S₆ p.1)) ∨ (w = -(5 / 9) ∧ p = model7S₇ p.1) ∨
        (model7Denom p = 0 ∧ (p = (0, 1 / 2) ∨ p = (1, 1) ∨
          (w < -1 ∧ p.1 = 1 + 1 / w ∧
            5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2 = 0))) := by
  constructor
  · rcases p with ⟨x, z⟩; rw [mem_unitSquare_iff] at hp; intro heq
    have h1 : 3 * x * (1 - x) * (5 + 9 * w * (1 - z) ^ 2 - 10 * z + 9 * z ^ 2) = 0 := by
      simpa [model7RegPos_apply] using congrArg Prod.fst heq
    have h2 : 6 * z * (1 - z) * (1 - 2 * z) * (1 + w * (1 - x)) = 0 := by
      simpa [model7RegPos_apply] using congrArg Prod.snd heq
    by_cases hx0 : x = 0
    · subst hx0; rcases mul_eq_zero.mp h2 with hzz | hw1
      · rcases m7_z_poly_zero_iff.mp hzz with rfl | rfl | rfl <;>
          simp [model7S₁_def, model7S₄_def, model7Denom_apply]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, Or.inl rfl⟩))))
    · by_cases hx1 : x = 1
      · subst hx1; rcases mul_eq_zero.mp h2 with hzz | hw1
        · rcases m7_z_poly_zero_iff.mp hzz with rfl | rfl | rfl <;>
            simp [model7S₂_def, model7S₃_def, model7Denom_apply]; norm_num
        · simp at hw1
      · have hquad : 5 + 9 * w * (1 - z) ^ 2 - 10 * z + 9 * z ^ 2 = 0 :=
          (mul_eq_zero.mp h1).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) hx0) (sub_ne_zero.mpr (Ne.symm hx1)))
        rcases mul_eq_zero.mp h2 with hzz | hw1
        · rcases m7_z_poly_zero_iff.mp hzz with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩)))))
          · norm_num at hquad
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, Or.inr rfl⟩))))
        · have hD0 : model7Denom (x, z) = 0 := by
            rw [model7_denom_eq_of_eq w x z, hw1, hquad]; ring
          have hx_pos : 0 < x := lt_of_le_of_ne hp.1 (Ne.symm hx0)
          have hx_lt : x < 1 := lt_of_le_of_ne hp.2.1 hx1
          have hw_neg : w < -1 := by nlinarith
          have hx_eq : x = 1 + 1 / w := by field_simp [show w ≠ 0 by linarith]; linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hD0, Or.inr (Or.inr ⟨hw_neg, hx_eq, hquad⟩)⟩)))))
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, h5 | h6⟩ | ⟨rfl, h7⟩ | ⟨_, h01 | h11 | ⟨hw, hx, hq⟩⟩)
    all_goals first
      | exact model7RegPos_S₁ w | exact model7RegPos_S₂ w | exact model7RegPos_S₃ w
      | exact model7RegPos_S₄ w | (rw [h5]; exact model7RegPos_S₅ p.2)
      | (rw [h6]; exact model7RegPos_S₆ p.1) | (rw [h7]; exact model7RegPos_S₇ p.1)
      | (rw [h01]; ext <;> simp) | (rw [h11]; ext <;> simp)
      | (ext <;> simp only [model7RegPos_apply, Prod.fst_zero, Prod.snd_zero]
         · rw [hq]; ring
         · rw [show 1 + w * (1 - p.1) = 0 by rw [hx]; field_simp [show w ≠ 0 by linarith]; ring]
           ring)

/-- Equilibrium classification of `model7RegPos w` on `model7PosDomain` (`D > 0`). -/
theorem model7RegPos_eq_zero_iff_of_mem_posDomain {w : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ model7PosDomain) :
    model7RegPos w p = 0 ↔
      p = model7S₁ ∨ p = model7S₂ ∨ p = model7S₃ ∨
        (w = -1 ∧ ((p = model7S₅ p.2 ∧ p.2 < 1 / 2) ∨ (p = model7S₆ p.1 ∧ 0 < p.1))) ∨
        (w = -(5 / 9) ∧ p = model7S₇ p.1) := by
  rw [mem_model7PosDomain_iff] at hp; rw [model7RegPos_eq_zero_iff_of_mem_unitSquare hp.1]
  have hDeq := model7Denom_at_equilibria p.1 p.2
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, h5 | h6⟩ | ⟨rfl, h7⟩ | ⟨hD0, _⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · linarith [hp.2, hDeq.2.2.2.1]
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨h5, by
        linarith [hp.2, show model7Denom p = 4 * (1 - 2 * p.2) from h5 ▸ hDeq.2.2.2.2.1]⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨h6, by
        linarith [hp.2, show model7Denom p = 9 * p.1 / 4 from h6 ▸ hDeq.2.2.2.2.2.1]⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h7⟩)))
    · linarith [hp.2]
  · rintro (rfl | rfl | rfl | ⟨rfl, ⟨h5, _⟩ | ⟨h6, _⟩⟩ | ⟨rfl, h7⟩) <;> tauto

/-- Equilibrium classification of `model7RegNeg w` on `model7NegDomain` (`D < 0`). -/
theorem model7RegNeg_eq_zero_iff_of_mem_negDomain {w : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ model7NegDomain) :
    model7RegNeg w p = 0 ↔ p = model7S₄ ∨ (w = -1 ∧ p = model7S₅ p.2 ∧ 1 / 2 < p.2) := by
  rw [mem_model7NegDomain_iff] at hp
  rw [model7RegNeg_eq_zero_iff, model7RegPos_eq_zero_iff_of_mem_unitSquare hp.1]
  have hsq := mem_unitSquare_iff.mp hp.1; have hDeq := model7Denom_at_equilibria p.1 p.2
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, h5 | h6⟩ | ⟨rfl, h7⟩ | ⟨hD0, _⟩)
    · linarith [hp.2, hDeq.1]
    · linarith [hp.2, hDeq.2.1]
    · linarith [hp.2, hDeq.2.2.1]
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, h5, by
        linarith [hp.2, show model7Denom p = 4 * (1 - 2 * p.2) from h5 ▸ hDeq.2.2.2.2.1]⟩
    · linarith [hp.2, hsq.1, show model7Denom p = 9 * p.1 / 4 from h6 ▸ hDeq.2.2.2.2.2.1]
    · linarith [hp.2, hsq.1, show model7Denom p = 4 + 5 * p.1 from h7 ▸ hDeq.2.2.2.2.2.2]
    · linarith [hp.2]
  · rintro (rfl | ⟨rfl, h5, _⟩) <;> tauto

/-- Table 7 deceleration parameter `q` and acceleration conditions at `S₁`–`S₇`. -/
theorem model7_table7_decel_values {w x_c z_c : ℝ} (hx_c : x_c ≠ 0) (hz_c : z_c ≠ 1 / 2)
    (hx0 : 0 ≤ x_c) :
    model7Decel w model7S₁ = (1 + 3 * w) / 2 ∧ (model7Decel w model7S₁ < 0 ↔ w < -(1 / 3)) ∧
    model7Decel w model7S₂ = -(1 / 3) ∧ model7Decel w model7S₃ = -1 ∧
    model7Decel w model7S₄ = (1 + 3 * w) / 2 ∧ (model7Decel w model7S₄ < 0 ↔ w < -(1 / 3)) ∧
    model7Decel (-1) (model7S₅ z_c) = -1 ∧ model7Decel (-1) (model7S₆ x_c) = -1 ∧
    model7Decel (-(5 / 9)) (model7S₇ x_c) = -(1 / 3) := by
  have hz12 : 1 - 2 * z_c ≠ 0 := by intro h; apply hz_c; linarith
  have hq1 : model7Decel w model7S₁ = (1 + 3 * w) / 2 := by
    simp [model7S₁_def, model7Denom_apply]; ring
  have hq4 : model7Decel w model7S₄ = (1 + 3 * w) / 2 := by
    simp [model7S₄_def, model7Denom_apply]; ring
  refine ⟨hq1, by rw [hq1]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    by simp [model7S₂_def, model7Denom_apply]; norm_num,
    by simp [model7S₃_def, model7Denom_apply]; norm_num, hq4,
    by rw [hq4]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    by simp only [model7S₅_apply, model7Decel_apply, model7Denom_apply]; field_simp [hz12]; ring,
    by simp only [model7S₆_apply, model7Decel_apply, model7Denom_apply]; field_simp [hx_c]; ring,
    by simp only [model7S₇_apply, model7Decel_apply, model7Denom_apply]
       field_simp [show 4 + 5 * x_c ≠ 0 by linarith]; ring⟩

/-- Table 7 dimensionless fluid density parameters `(Ω_f = 1 - x, Ω_dm^eff = x)` at `S₁`–`S₇`. -/
theorem model7_table7_densities (x_c z_c : ℝ) :
    (1 - model7S₁.1 = 1 ∧ model7S₁.1 = 0) ∧ (1 - model7S₂.1 = 0 ∧ model7S₂.1 = 1) ∧
    (1 - model7S₃.1 = 0 ∧ model7S₃.1 = 1) ∧ (1 - model7S₄.1 = 1 ∧ model7S₄.1 = 0) ∧
    (1 - (model7S₅ z_c).1 = 1 ∧ (model7S₅ z_c).1 = 0) ∧
    (1 - (model7S₆ x_c).1 = 1 - x_c ∧ (model7S₆ x_c).1 = x_c) ∧
    (1 - (model7S₇ x_c).1 = 1 - x_c ∧ (model7S₇ x_c).1 = x_c) := by
  simp [model7S₁_def, model7S₂_def, model7S₃_def, model7S₄_def]

/-! ### 4. Jacobians and Characteristic Polynomial Eigenvalues (Table 7) -/

theorem hasFDerivAt_model7RegPos (w x z : ℝ) :
    let A := 5 + 9 * w * (1 - z) ^ 2 - 10 * z + 9 * z ^ 2
    let Az := -18 * w * (1 - z) - 10 + 18 * z
    let a := 3 * (1 - 2 * x) * A; let b := 3 * x * (1 - x) * Az
    let c := -(6 * w * z * (1 - z) * (1 - 2 * z))
    let d := 6 * (1 - 6 * z + 6 * z ^ 2) * (1 + w * (1 - x))
    HasFDerivAt (model7RegPos w) (ODE.prodMatrixCLM !![a, b; c, d]) (x, z) := by
  intro A Az a b c d; let p₀ : ℝ × ℝ := (x, z)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ; let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx := dx.hasFDerivAt (x := p₀); have hz := dz.hasFDerivAt (x := p₀)
  have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ 5 + 9 * w * (1 - p.2) ^ 2 - 10 * p.2 + 9 * p.2 ^ 2)
      (Az • dz) p₀ :=
    ((((hasFDerivAt_const 5 p₀).add (((hz.const_sub 1).pow 2).const_mul (9 * w))).sub
      (hz.const_mul 10)).add ((hz.pow 2).const_mul 9)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [p₀, Az, dz]; ring)
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model7RegPos w p).1) (a • dx + b • dz) p₀ :=
    (((hx.const_mul 3).fun_mul (hx.const_sub 1)).fun_mul hA).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [p₀, a, b, A, dx, dz]; ring)
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model7RegPos w p).2) (c • dx + d • dz) p₀ :=
    ((((hz.const_mul 6).fun_mul (hz.const_sub 1)).fun_mul ((hz.const_mul 2).const_sub 1)).fun_mul
      (((hx.const_sub 1).const_mul w).const_add 1)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [p₀, c, d, dx, dz]; ring)
  exact hasFDerivAt_prodMatrixCLM hf1 hf2

theorem hasFDerivAt_model7RegNeg (w x z : ℝ) :
    let A := 5 + 9 * w * (1 - z) ^ 2 - 10 * z + 9 * z ^ 2
    let Az := -18 * w * (1 - z) - 10 + 18 * z
    let a := -(3 * (1 - 2 * x) * A); let b := -(3 * x * (1 - x) * Az)
    let c := 6 * w * z * (1 - z) * (1 - 2 * z)
    let d := -(6 * (1 - 6 * z + 6 * z ^ 2) * (1 + w * (1 - x)))
    HasFDerivAt (model7RegNeg w) (ODE.prodMatrixCLM !![a, b; c, d]) (x, z) := by
  intro A Az a b c d; have h := (hasFDerivAt_model7RegPos w x z).neg
  change HasFDerivAt (model7RegNeg w) _ (x, z) at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  ext <;> simp [ODE.prodMatrixCLM_apply, a, b, c, d, A, Az] <;> ring

private lemma m7_jac {f : ℝ × ℝ → ℝ × ℝ} {p₀ q : ℝ × ℝ} {a b c d : ℝ} {l₀ l₁ : ℂ}
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hp : p₀ = q)
    (hf : HasFDerivAt f (ODE.prodMatrixCLM !![a, b; c, d]) q)
    (htri : M 1 0 = 0 ∨ M 0 1 = 0)
    (h00 : a = M 0 0) (h01 : b = M 0 1) (h10 : c = M 1 0) (h11 : d = M 1 1)
    (hl₀ : (M 0 0 : ℂ) = l₀) (hl₁ : (M 1 1 : ℂ) = l₁) :
    HasFDerivAt f (ODE.prodMatrixCLM M) p₀ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = l₀ ∨ μ = l₁ := by
  subst hp
  have heq : !![a, b; c, d] = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  refine ⟨heq ▸ hf, fun μ ↦ by simpa [hl₀, hl₁] using charpoly_roots_of_diag_zero htri μ⟩

theorem model7_jacobian_S₁ (w : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (5 + 9 * w), 0; 0, 6 * (1 + w)]
    HasFDerivAt (model7RegPos w) (ODE.prodMatrixCLM M) model7S₁ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * (5 + 9 * w) : ℝ) : ℂ) ∨ μ = ((6 * (1 + w) : ℝ) : ℂ) := by
  intro M; exact m7_jac M model7S₁_def (hasFDerivAt_model7RegPos w 0 0) (Or.inl rfl)
    (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring) rfl rfl
theorem model7_jacobian_S₂ (w : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * (5 + 9 * w), 0; 0, 6]
    HasFDerivAt (model7RegPos w) (ODE.prodMatrixCLM M) model7S₂ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-3 * (5 + 9 * w) : ℝ) : ℂ) ∨ μ = (6 : ℂ) := by
  intro M; exact m7_jac M model7S₂_def (hasFDerivAt_model7RegPos w 1 0) (Or.inl rfl)
    (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring) rfl rfl
theorem model7_jacobian_S₃ (w : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-(27 / 4) * (1 + w), 0; 0, -3]
    HasFDerivAt (model7RegPos w) (ODE.prodMatrixCLM M) model7S₃ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-(27 / 4) * (1 + w) : ℝ) : ℂ) ∨ μ = (-3 : ℂ) := by
  intro M; exact m7_jac M model7S₃_def (hasFDerivAt_model7RegPos w 1 (1 / 2)) (Or.inl rfl)
    (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring)
    rfl (by simp [M])
theorem model7_jacobian_S₄ (w : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-12, 0; 0, -6 * (1 + w)]
    HasFDerivAt (model7RegNeg w) (ODE.prodMatrixCLM M) model7S₄ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (-12 : ℂ) ∨ μ = ((-6 * (1 + w) : ℝ) : ℂ) := by
  intro M; exact m7_jac M model7S₄_def (hasFDerivAt_model7RegNeg w 0 1) (Or.inl rfl)
    (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring)
    (by simp [M]) rfl
theorem model7_jacobian_S₅_pos (z_c : ℝ) :
    let m₂₁ := 6 * z_c * (1 - z_c) * (1 - 2 * z_c)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![12 * (2 * z_c - 1), 0; m₂₁, 0]
    HasFDerivAt (model7RegPos (-1)) (ODE.prodMatrixCLM M) (model7S₅ z_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((12 * (2 * z_c - 1) : ℝ) : ℂ) ∨ μ = 0 := by
  intro m₂₁ M; exact m7_jac M (model7S₅_apply z_c) (hasFDerivAt_model7RegPos (-1) 0 z_c)
    (Or.inr rfl) (by dsimp [M]; ring) (by dsimp [M]; ring)
    (by dsimp [M, m₂₁]; ring) (by dsimp [M]; ring) rfl rfl
theorem model7_jacobian_S₅_neg (z_c : ℝ) :
    let m₂₁ := -(6 * z_c * (1 - z_c) * (1 - 2 * z_c))
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-12 * (2 * z_c - 1), 0; m₂₁, 0]
    HasFDerivAt (model7RegNeg (-1)) (ODE.prodMatrixCLM M) (model7S₅ z_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-12 * (2 * z_c - 1) : ℝ) : ℂ) ∨ μ = 0 := by
  intro m₂₁ M; exact m7_jac M (model7S₅_apply z_c) (hasFDerivAt_model7RegNeg (-1) 0 z_c)
    (Or.inr rfl) (by dsimp [M]; ring) (by dsimp [M]; ring)
    (by dsimp [M, m₂₁]; ring) (by dsimp [M]; ring) rfl rfl
theorem model7_jacobian_S₆ (x_c : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 24 * x_c * (1 - x_c); 0, -3 * x_c]
    HasFDerivAt (model7RegPos (-1)) (ODE.prodMatrixCLM M) (model7S₆ x_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = ((-3 * x_c : ℝ) : ℂ) := by
  intro M; exact m7_jac M (model7S₆_apply x_c) (hasFDerivAt_model7RegPos (-1) x_c (1 / 2))
    (Or.inl rfl) (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring)
    (by dsimp [M]; ring) rfl rfl
theorem model7_jacobian_S₇ (x_c : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, (2 / 3) * (4 + 5 * x_c)]
    HasFDerivAt (model7RegPos (-(5 / 9))) (ODE.prodMatrixCLM M) (model7S₇ x_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = (((2 / 3) * (4 + 5 * x_c) : ℝ) : ℂ) := by
  intro M; exact m7_jac M (model7S₇_apply x_c) (hasFDerivAt_model7RegPos (-(5 / 9)) x_c 0)
    (Or.inl rfl) (by dsimp [M]; ring) (by dsimp [M]; ring) (by dsimp [M]; ring)
    (by dsimp [M]; ring) rfl rfl

/-! ### 5. Local Stability and Physical-Domain Instability (`S₁`–`S₇`) -/

private lemma m7_min_half_pos {δ : ℝ} (hδ : 0 < δ) : 0 < min (δ / 2) (1 / 2) :=
  lt_min (half_pos hδ) (by norm_num)
private lemma m7_min_half_ball0 {δ : ℝ} (hδ : 0 < δ) : min (δ / 2) (1 / 2) ∈ ball (0 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (m7_min_half_pos hδ)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)
private lemma m7_min_half_ball1 {δ : ℝ} (hδ : 0 < δ) :
    1 - min (δ / 2) (1 / 2) ∈ ball (1 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (m7_min_half_pos hδ)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)
private lemma m7_ball_prod {x₀ z₀ x z δ : ℝ} (hx : x ∈ ball x₀ δ) (hz : z ∈ ball z₀ δ) :
    (x, z) ∈ ball (x₀, z₀) δ := by
  rw [mem_ball_iff_norm]; exact max_lt (mem_ball_iff_norm.mp hx) (mem_ball_iff_norm.mp hz)

private lemma m7_edge_lip (c : ℝ) :
    LocallyLipschitzOn univ (fun z : ℝ ↦ c * z * (1 - z) * (1 - 2 * z)) :=
  locallyLipschitzOn_univ_of_contDiff
    ((((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).of_le le_top)

private lemma m7_not_stabIn_edge_z0_pos {f : ℝ × ℝ → ℝ × ℝ} {x₀ c : ℝ}
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) (hc : 0 < c)
    (hedge : ∀ z, f (x₀, z) = (0, c * z * (1 - z) * (1 - 2 * z))) :
    ¬ ODE.IsLyapunovStableIn f unitSquare (x₀, 0) :=
  not_isLyapunovStableIn_edge_z_add (by norm_num : (0 : ℝ) < 1 / 4) (m7_edge_lip c) hedge
    (fun z hz h0 ↦ by
      have hle : z ≤ 1 / 4 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos h0] using hz
      have h1z : 0 < 1 - z := by linarith
      have h12z : 0 < 1 - 2 * z := by linarith
      positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), m7_min_half_ball0 hδ, mem_unitSquare_iff.mpr
      ⟨hx0, hx1, (m7_min_half_pos hδ).le, (min_le_right _ _).trans (by norm_num)⟩,
      m7_min_half_pos hδ⟩

private lemma m7_center_radius {g h : ℝ × ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {p₀ : ℝ × ℝ} (hg0 : 0 < g p₀) :
    ∃ r₀ > 0, ∃ C ≥ 0, (∀ p ∈ closedBall p₀ r₀, g p₀ / 2 ≤ g p) ∧
      ∀ p ∈ closedBall p₀ r₀, |h p| ≤ C := by
  obtain ⟨r₁, hr₁, hmem⟩ :=
    Metric.mem_nhds_iff.mp (hg.continuousAt (Ioi_mem_nhds (half_lt_self hg0)))
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall p₀ (r₁ / 2)).exists_bound_of_continuousOn hh.continuousOn
  exact ⟨r₁ / 2, half_pos hr₁, C, (norm_nonneg _).trans (hC p₀ (mem_closedBall_self
    (half_pos hr₁).le)), fun p hp ↦ (hmem ((mem_closedBall.mp hp).trans_lt
      (half_lt_self hr₁))).le, fun p hp ↦ by simpa [Real.norm_eq_abs] using hC p hp⟩

private lemma m7_S₅_lyapunov_aux {f : ℝ × ℝ → ℝ × ℝ} {z_c s : ℝ} (hf₀ : f (0, z_c) = 0)
    (hs : 0 < s * (1 - 2 * z_c))
    (hf₁ : ∀ p, (f p).1 = -(p.1 - 0) * (12 * (1 - p.1) * (s * (1 - 2 * p.2))))
    (hf₂ : ∀ p, (f p).2 = s * (6 * p.2 * (1 - p.2) * (1 - 2 * p.2)) * (p.1 - 0)) :
    ODE.IsLyapunovStable f (0, z_c) := by
  let gx : ℝ × ℝ → ℝ := fun p ↦ 12 * (1 - p.1) * (s * (1 - 2 * p.2))
  let h : ℝ × ℝ → ℝ := fun p ↦ s * (6 * p.2 * (1 - p.2) * (1 - 2 * p.2))
  have hgx_pos : 0 < gx (0, z_c) := by dsimp [gx]; nlinarith
  obtain ⟨r₀, hr₀, C, hC0, hgx_le, hC⟩ := m7_center_radius (by fun_prop : Continuous gx)
    (by fun_prop : Continuous h) hgx_pos
  refine isLyapunovStable_center_x hf₀ hr₀ (half_pos hgx_pos) hC0 fun p hp ↦
    ⟨⟨gx p, hf₁ p, hgx_le p hp⟩, ?_⟩
  have hle : |h p| ≤ C := hC p hp
  rw [hf₂ p, abs_mul]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

theorem model7_S₅_isLyapunovStable_pos {z_c : ℝ} (hz : z_c < 1 / 2) :
    ODE.IsLyapunovStable (model7RegPos (-1)) (model7S₅ z_c) := by
  rw [model7S₅_apply]; refine m7_S₅_lyapunov_aux (s := 1) (by simp) (by linarith)
    (fun p ↦ by simp only [model7RegPos_apply]; ring)
    (fun p ↦ by simp only [model7RegPos_apply]; ring)
theorem model7_S₅_isLyapunovStable_neg {z_c : ℝ} (hz : 1 / 2 < z_c) :
    ODE.IsLyapunovStable (model7RegNeg (-1)) (model7S₅ z_c) := by
  rw [model7S₅_apply]; refine m7_S₅_lyapunov_aux (s := -1) (by simp) (by linarith)
    (fun p ↦ by simp only [model7RegNeg_apply]; ring)
    (fun p ↦ by simp only [model7RegNeg_apply]; ring)

theorem model7_S₆_isLyapunovStable {x_c : ℝ} (hx : 0 < x_c) :
    ODE.IsLyapunovStable (model7RegPos (-1)) (model7S₆ x_c) := by
  let gz : ℝ × ℝ → ℝ := fun p ↦ 12 * p.1 * p.2 * (1 - p.2)
  let h : ℝ × ℝ → ℝ := fun p ↦ 24 * p.1 * (1 - p.1)
  have hgz_pos : 0 < gz (model7S₆ x_c) := by simp only [gz, model7S₆_apply]; linarith
  obtain ⟨r₀, hr₀, C, hC0, hgz_le, hC⟩ := m7_center_radius (by fun_prop : Continuous gz)
    (by fun_prop : Continuous h) hgz_pos
  refine isLyapunovStable_center_z (model7RegPos_S₆ x_c) hr₀ (half_pos hgz_pos) hC0
    fun p hp ↦ ⟨⟨gz p, by simp only [model7RegPos_apply, model7S₆_apply]; dsimp [gz]; ring,
      hgz_le p hp⟩, ?_⟩
  have hle : |h p| ≤ C := hC p hp
  rw [show (model7RegPos (-1) p).1 = h p * (p.2 - (model7S₆ x_c).2) by
    simp only [model7RegPos_apply, model7S₆_apply]; dsimp [h]; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

theorem model7_S₁_isLocallyAsymptoticallyStable {w : ℝ} (hw : w < -1) :
    ODE.IsLocallyAsymptoticallyStable (model7RegPos w) model7S₁ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model7RegPos_S₁ w)
    (model7_jacobian_S₁ w).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith)
theorem model7_S₁_isLyapunovStable {w : ℝ} (hw : w ≤ -1) :
    ODE.IsLyapunovStable (model7RegPos w) model7S₁ := by
  rcases hw.lt_or_eq with hlt | rfl
  · exact (model7_S₁_isLocallyAsymptoticallyStable hlt).isLyapunovStable
  · rw [model7S₁_def, ← model7S₅_apply 0]; exact model7_S₅_isLyapunovStable_pos (by norm_num)
theorem model7_S₁_not_isLyapunovStableIn {w : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStableIn (model7RegPos w) unitSquare model7S₁ := by
  rw [model7S₁_def]; exact m7_not_stabIn_edge_z0_pos le_rfl zero_le_one
    (by linarith : 0 < 6 * (1 + w)) fun z ↦ by ext <;> simp [model7RegPos_apply]; ring
theorem model7_S₁_not_isLyapunovStable {w : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStable (model7RegPos w) model7S₁ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn model7S₁_mem_posDomain.1
    (model7_S₁_not_isLyapunovStableIn hw)

theorem model7_S₂_not_isLyapunovStableIn (w : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model7RegPos w) unitSquare model7S₂ := by
  rw [model7S₂_def]; exact m7_not_stabIn_edge_z0_pos zero_le_one le_rfl
    (by norm_num : (0 : ℝ) < 6) fun z ↦ by ext <;> simp [model7RegPos_apply]
theorem model7_S₂_not_isLyapunovStable (w : ℝ) :
    ¬ ODE.IsLyapunovStable (model7RegPos w) model7S₂ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn model7S₂_mem_posDomain.1
    (model7_S₂_not_isLyapunovStableIn w)

theorem model7_S₃_isLocallyAsymptoticallyStable {w : ℝ} (hw : -1 < w) :
    ODE.IsLocallyAsymptoticallyStable (model7RegPos w) model7S₃ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model7RegPos_S₃ w)
    (model7_jacobian_S₃ w).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; norm_num)
theorem model7_S₃_isLyapunovStable {w : ℝ} (hw : -1 ≤ w) :
    ODE.IsLyapunovStable (model7RegPos w) model7S₃ := by
  rcases hw.lt_or_eq with hgt | h_eq
  · exact (model7_S₃_isLocallyAsymptoticallyStable hgt).isLyapunovStable
  · rw [← h_eq, model7S₃_def, ← model7S₆_apply 1]; exact model7_S₆_isLyapunovStable one_pos
theorem model7_S₃_not_isLyapunovStableIn {w : ℝ} (hw : w < -1) :
    ¬ ODE.IsLyapunovStableIn (model7RegPos w) unitSquare model7S₃ := by
  let g : ℝ → ℝ := fun z ↦ -(5 + 9 * w * (1 - z) ^ 2 - 10 * z + 9 * z ^ 2)
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp ((by fun_prop : Continuous g).continuousAt
    (Ioi_mem_nhds (by dsimp [g]; linarith : 0 < g (1 / 2))))
  refine not_isLyapunovStableIn_chetaev_x_sub (r₀ := min (1 / 4) (r₁ / 2)) isOpen_univ
    (lt_min (by norm_num) (half_pos hr₁)) (subset_univ _) (locallyLipschitzOn_model7RegPos w)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(1 - min (δ / 2) (1 / 2), 1 / 2),
      ⟨m7_ball_prod (m7_min_half_ball1 hδ) (mem_ball_self hδ), mem_unitSquare_iff.mpr
        ⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith [m7_min_half_pos hδ],
          by norm_num, by norm_num⟩⟩, by simp only [model7S₃_def]; linarith [m7_min_half_pos hδ]⟩
  have hp' := mem_closedBall_iff_norm.mp hp
  have hpx : |p.1 - 1| ≤ 1 / 4 := by
    simpa [model7S₃_def] using ((le_max_left _ _).trans hp').trans (min_le_left _ _)
  have hgn : 0 < g p.2 := hmem <| mem_ball_iff_norm.mpr <|
    (by simpa [model7S₃_def] using ((le_max_right _ _).trans hp').trans (min_le_right _ _) :
      |p.2 - 1 / 2| ≤ r₁ / 2).trans_lt (half_lt_self hr₁)
  rw [model7RegPos_apply]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (by linarith [(abs_le.mp hpx).1]))
    (sub_pos.mpr (by simpa [model7S₃_def] using hlt))) (by dsimp [g] at hgn; linarith)
theorem model7_S₃_not_isLyapunovStable {w : ℝ} (hw : w < -1) :
    ¬ ODE.IsLyapunovStable (model7RegPos w) model7S₃ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn model7S₃_mem_posDomain.1
    (model7_S₃_not_isLyapunovStableIn hw)

theorem model7_S₄_isLocallyAsymptoticallyStable {w : ℝ} (hw : -1 < w) :
    ODE.IsLocallyAsymptoticallyStable (model7RegNeg w) model7S₄ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model7RegNeg_S₄ w)
    (model7_jacobian_S₄ w).1 (Or.inl rfl) (by dsimp; norm_num) (by dsimp; linarith)
theorem model7_S₄_isLyapunovStable {w : ℝ} (hw : -1 ≤ w) :
    ODE.IsLyapunovStable (model7RegNeg w) model7S₄ := by
  rcases hw.lt_or_eq with hgt | h_eq
  · exact (model7_S₄_isLocallyAsymptoticallyStable hgt).isLyapunovStable
  · rw [← h_eq, model7S₄_def, ← model7S₅_apply 1]
    exact model7_S₅_isLyapunovStable_neg (by norm_num)
theorem model7_S₄_not_isLyapunovStableIn {w : ℝ} (hw : w < -1) :
    ¬ ODE.IsLyapunovStableIn (model7RegNeg w) unitSquare model7S₄ := by
  rw [model7S₄_def]; refine not_isLyapunovStableIn_edge_z_sub (by norm_num : (0 : ℝ) < 1 / 4)
    (m7_edge_lip (-6 * (1 + w))) (fun z ↦ by ext <;> simp [model7RegNeg_apply]; ring)
    (fun z hz h1 ↦ ?_) fun δ hδ ↦ ⟨1 - min (δ / 2) (1 / 2), m7_min_half_ball1 hδ,
      mem_unitSquare_iff.mpr ⟨le_rfl, zero_le_one, by linarith [min_le_right (δ / 2) (1 / 2)],
        by linarith [m7_min_half_pos hδ]⟩, by linarith [m7_min_half_pos hδ]⟩
  have hge : 3 / 4 ≤ z := by linarith [(abs_le.mp (mem_closedBall_iff_norm.mp hz)).1]
  nlinarith [mul_pos (mul_pos (by linarith : 0 < -6 * (1 + w)) (by linarith : 0 < z))
    (sub_pos.mpr h1)]
theorem model7_S₄_not_isLyapunovStable {w : ℝ} (hw : w < -1) :
    ¬ ODE.IsLyapunovStable (model7RegNeg w) model7S₄ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn model7S₄_mem_negDomain.1
    (model7_S₄_not_isLyapunovStableIn hw)

theorem model7_S₇_not_isLyapunovStableIn {x_c : ℝ} (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model7RegPos (-(5 / 9))) unitSquare (model7S₇ x_c) := by
  refine not_isLyapunovStableIn_chetaev_z_add (r₀ := 1 / 4) isOpen_univ (by norm_num)
    (subset_univ _) (locallyLipschitzOn_model7RegPos (-(5 / 9))) (fun p hp hlt ↦ ?_)
    fun δ hδ ↦ ⟨(x_c, min (δ / 2) (1 / 2)), ⟨m7_ball_prod (mem_ball_self hδ)
      (m7_min_half_ball0 hδ), mem_unitSquare_iff.mpr ⟨hx0, hx1, (m7_min_half_pos hδ).le,
        (min_le_right _ _).trans (by norm_num)⟩⟩,
      by simp only [model7S₇_apply]; exact m7_min_half_pos hδ⟩
  have hp' : ‖p - (x_c, (0 : ℝ))‖ ≤ 1 / 4 := by
    simpa [model7S₇_apply] using mem_closedBall_iff_norm.mp hp
  have hpx : -(1 / 4 : ℝ) ≤ p.1 - x_c := (abs_le.mp ((le_max_left _ _).trans hp')).1
  have hpz : p.2 ≤ 1 / 4 := (abs_le.mp (by simpa using (le_max_right _ _).trans hp')).2
  have hz_pos : 0 < p.2 := by simpa [model7S₇_apply] using hlt
  have h1z : 0 < 1 - p.2 := by linarith
  have h12z : 0 < 1 - 2 * p.2 := by linarith
  have hw_pos : 0 < 1 + -(5 / 9 : ℝ) * (1 - p.1) := by linarith
  rw [model7RegPos_apply]; positivity
theorem model7_S₇_not_isLyapunovStable {x_c : ℝ} (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStable (model7RegPos (-(5 / 9))) (model7S₇ x_c) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (model7S₇_mem_posDomain hx0 hx1).1
    (model7_S₇_not_isLyapunovStableIn hx0 hx1)

end Papers.arxiv_2502_03256
