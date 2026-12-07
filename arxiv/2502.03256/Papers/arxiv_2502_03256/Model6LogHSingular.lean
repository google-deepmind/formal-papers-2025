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

public import Papers.arxiv_2502_03256.Model6LogH

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Model 6 (`ξ < 0`): Regularized Subdomains, Phase Space, and Section 3.6 Errata

Section 3.6 (`\label{model-6}`, `\ref{RG1-DS-6-new}`, `\ref{RG2-DS-6-new}`) and Table 6
(`\label{six-table}`, `ξ < 0`) of `arXiv:2502.03256v2`: `model6LeftDomain`
(`model6LeftDomain_def`), `model6RightDomain` (`model6RightDomain_def`), `model6RegLeft`
(`model6RegLeft_def`), `model6RegRight` (`model6RegRight_def`), `model6P₁`–`model6P₇`
(`model6P₁_def`, `model6P₂_def`, `model6P₃_def`, `model6P₄_def`, `model6P₅_def`, `model6P₆_def`,
`model6P₇_def`), `model6PhiPlus` (`model6PhiPlus_def`), `model6PhiMinus` (`model6PhiMinus_def`),
`model6PsiPlus` (`model6PsiPlus_def`), `model6PsiMinus` (`model6PsiMinus_def`), Jacobians,
attractors, and Section 3.6 `ξ < 0` errata under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2502_03256
open Filter Matrix Metric Set Topology

/-! ### 1. Subdomains, Regularized ODEs (`RG1-DS-6-new`, `RG2-DS-6-new`), and Well-Posedness -/
/-- Left physical subdomain `0 ≤ x < ξ / (ξ - 1), 0 ≤ z ≤ 1` for `ξ < 0`. -/
def model6LeftDomain (ξ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < model6SingX ξ ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
theorem model6LeftDomain_def (ξ : ℝ) : model6LeftDomain ξ =
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < model6SingX ξ ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by rfl
@[simp] theorem mem_model6LeftDomain_iff {ξ : ℝ} {p : ℝ × ℝ} :
    p ∈ model6LeftDomain ξ ↔ 0 ≤ p.1 ∧ p.1 < model6SingX ξ ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by rfl
/-- Right physical subdomain `ξ / (ξ - 1) < x ≤ 1, 0 ≤ z ≤ 1` for `ξ < 0`. -/
def model6RightDomain (ξ : ℝ) : Set (ℝ × ℝ) :=
  {p | model6SingX ξ < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
theorem model6RightDomain_def (ξ : ℝ) : model6RightDomain ξ =
    {p : ℝ × ℝ | model6SingX ξ < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by rfl
@[simp] theorem mem_model6RightDomain_iff {ξ : ℝ} {p : ℝ × ℝ} :
    p ∈ model6RightDomain ξ ↔ model6SingX ξ < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by rfl
theorem model6LeftDomain_subset_unitSquare {ξ : ℝ} (hξ : ξ < 0) :
    model6LeftDomain ξ ⊆ unitSquare := fun _ hp ↦
  mem_unitSquare_iff.mpr ⟨hp.1, hp.2.1.le.trans (model6SingX_mem_Ioo hξ).2.le, hp.2.2⟩
theorem model6RightDomain_subset_unitSquare {ξ : ℝ} (hξ : ξ < 0) :
    model6RightDomain ξ ⊆ unitSquare := fun _ hp ↦
  mem_unitSquare_iff.mpr ⟨(model6SingX_mem_Ioo hξ).1.le.trans hp.1.le, hp.2⟩
theorem model6_denom_neg_of_mem_left {ξ : ℝ} (hξ : ξ < 0) {p : ℝ × ℝ}
    (hp : p ∈ model6LeftDomain ξ) : ξ * (1 - p.1) + p.1 < 0 :=
  model6_denom_eq_sub (by linarith) ▸ mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hp.2.1)
theorem model6_denom_pos_of_mem_right {ξ : ℝ} (hξ : ξ < 0) {p : ℝ × ℝ}
    (hp : p ∈ model6RightDomain ξ) : 0 < ξ * (1 - p.1) + p.1 :=
  model6_denom_eq_sub (by linarith) ▸ mul_pos (by linarith) (sub_pos.mpr hp.1)
/-- Left regularized vector field (`\ref{RG1-DS-6-new}`) under `dN = (ξ/(ξ - 1) - x) dτ`. -/
noncomputable def model6RegLeft (w ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
    -3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ)))
theorem model6RegLeft_def (w ξ : ℝ) : model6RegLeft w ξ = fun p : ℝ × ℝ ↦
    (-3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
      -3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ))) := by rfl
@[simp] theorem model6RegLeft_apply (w ξ : ℝ) (p : ℝ × ℝ) : model6RegLeft w ξ p =
    (-3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
      -3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ))) := by rfl
/-- Right regularized vector field (`\ref{RG2-DS-6-new}`) under `dN = (x - ξ/(ξ - 1)) dτ`. -/
noncomputable def model6RegRight (w ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
    3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ)))
theorem model6RegRight_def (w ξ : ℝ) : model6RegRight w ξ = fun p : ℝ × ℝ ↦
    (3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
      3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ))) := by rfl
@[simp] theorem model6RegRight_apply (w ξ : ℝ) (p : ℝ × ℝ) : model6RegRight w ξ p =
    (3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
      3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ))) := by rfl
private noncomputable abbrev m6s_vec (s w ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s * 3 * p.1 * (1 - p.1) * (1 + w - ξ) / (1 - ξ),
    s * 3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (1 - ξ)))
private lemma m6s_eqL {w ξ} : model6RegLeft w ξ = m6s_vec (-1) w ξ := by ext <;> simp
private lemma m6s_eqR {w ξ} : model6RegRight w ξ = m6s_vec 1 w ξ := by ext <;> simp
private noncomputable abbrev m6s_g₂ (s w ξ : ℝ) (p : ℝ × ℝ) : ℝ :=
  s * 3 * ξ * (1 + w * (1 - p.1)) / (2 * (1 - ξ))
private lemma m6s_g₂_cont (s w ξ : ℝ) : Continuous (m6s_g₂ s w ξ) := by fun_prop
private lemma m6s_snd (s w ξ : ℝ) (p : ℝ × ℝ) :
    (m6s_vec s w ξ p).2 = p.2 * (1 - p.2) * m6s_g₂ s w ξ p := by ring
private lemma m6s_wp (s w ξ : ℝ) : ContDiff ℝ 1 (m6s_vec s w ξ) ∧
    LocallyLipschitzOn univ (m6s_vec s w ξ) ∧ ODE.IsPositivelyInvariant (m6s_vec s w ξ)
      unitSquare ∧ ∀ {p₀}, p₀ ∈ unitSquare → ∃ sol, ODE.IsGlobalForwardODESol (m6s_vec s w ξ)
        univ p₀ sol ∧ (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧ ∀ δ, ODE.IsGlobalForwardODESol
          (m6s_vec s w ξ) univ p₀ δ → EqOn δ sol (Ici 0) :=
  have hc : ContDiff ℝ 1 (m6s_vec s w ξ) := by fun_prop
  have hl := locallyLipschitzOn_univ_of_contDiff hc; have hg := m6s_g₂_cont s w ξ
  have hf₁ : ∀ p, (m6s_vec s w ξ p).1 = p.1 * (1 - p.1) * (s * 3 * (1 + w - ξ) / (1 - ξ)) :=
    fun p ↦ by ring
  ⟨hc, hl, unitSquare_positivelyInvariant_of_factored continuous_const hg hf₁ (m6s_snd s w ξ),
    existsUnique_globalForward_unitSquare hl continuous_const hg hf₁ (m6s_snd s w ξ)⟩
private lemma m6s_mem {s w ξ : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (m6s_vec s w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).1 ∈ Icc 0 1 ∧ (sol t).2 ∈ Icc 0 1 := mem_prod.mp (unitSquare_eq_prod ▸
  (m6s_wp s w ξ).2.2.1 sol (by rwa [hsol.apply_zero]) (by rwa [hsol.apply_zero]) t ht)
private lemma m6s_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (sol u).1) (f (sol t)).1 (Ici t) t ∧
    HasDerivWithinAt (fun u ↦ (sol u).2) (f (sol t)).2 (Ici t) t :=
  let d := h.hasDerivWithinAt_Ici ht
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t d,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t d⟩
private lemma m6s_rhs_eq {s w ξ : ℝ} (hs : s = -1 ∨ s = 1) (hξ : ξ ≠ 1) {p : ℝ × ℝ}
    (hx : p.1 ≠ model6SingX ξ) : model6RHS w ξ p = (s * (p.1 - model6SingX ξ))⁻¹ •
      m6s_vec s w ξ p := by
  have h1ξ := sub_ne_zero.mpr hξ.symm; have hxs := sub_ne_zero.mpr hx
  rcases hs with rfl | rfl <;> ext <;> simp only [model6RHS_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, model6_denom_eq_sub hξ (x := p.1)] <;> field_simp [h1ξ, hxs]
theorem model6RHS_eq_inv_mul_model6RegLeft {w ξ : ℝ} (hξ : ξ ≠ 1) {p : ℝ × ℝ}
    (hx : p.1 ≠ model6SingX ξ) : model6RHS w ξ p = (model6SingX ξ - p.1)⁻¹ •
      model6RegLeft w ξ p := by rw [m6s_eqL, m6s_rhs_eq (Or.inl rfl) hξ hx]; congr 2; ring
theorem model6RHS_eq_inv_mul_model6RegRight {w ξ : ℝ} (hξ : ξ ≠ 1) {p : ℝ × ℝ}
    (hx : p.1 ≠ model6SingX ξ) : model6RHS w ξ p = (p.1 - model6SingX ξ)⁻¹ •
      model6RegRight w ξ p := by rw [m6s_eqR, m6s_rhs_eq (Or.inr rfl) hξ hx]; congr 2; ring
theorem contDiff_model6RegLeft (w ξ : ℝ) : ContDiff ℝ 1 (model6RegLeft w ξ) :=
  m6s_eqL ▸ (m6s_wp (-1) w ξ).1
theorem contDiff_model6RegRight (w ξ : ℝ) : ContDiff ℝ 1 (model6RegRight w ξ) :=
  m6s_eqR ▸ (m6s_wp 1 w ξ).1
theorem locallyLipschitzOn_model6RegLeft (w ξ : ℝ) :
    LocallyLipschitzOn univ (model6RegLeft w ξ) := m6s_eqL ▸ (m6s_wp (-1) w ξ).2.1
theorem locallyLipschitzOn_model6RegRight (w ξ : ℝ) :
    LocallyLipschitzOn univ (model6RegRight w ξ) := m6s_eqR ▸ (m6s_wp 1 w ξ).2.1
theorem existsUnique_globalForward_model6RegLeft (w ξ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol, ODE.IsGlobalForwardODESol (model6RegLeft w ξ) univ p₀ sol ∧ (∀ t ∈ Ici 0,
      sol t ∈ unitSquare) ∧ ∀ δ, ODE.IsGlobalForwardODESol (model6RegLeft w ξ) univ p₀ δ →
      EqOn δ sol (Ici 0) := m6s_eqL ▸ (m6s_wp (-1) w ξ).2.2.2 hp₀
theorem existsUnique_globalForward_model6RegRight (w ξ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol, ODE.IsGlobalForwardODESol (model6RegRight w ξ) univ p₀ sol ∧ (∀ t ∈ Ici 0,
      sol t ∈ unitSquare) ∧ ∀ δ, ODE.IsGlobalForwardODESol (model6RegRight w ξ) univ p₀ δ →
      EqOn δ sol (Ici 0) := m6s_eqR ▸ (m6s_wp 1 w ξ).2.2.2 hp₀
private lemma m6s_inv_fst {s w ξ : ℝ} (hξ : ξ < 0) (hle : ξ ≤ 1 + w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (m6s_vec s w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    s * (sol 0).1 ≤ s * (sol t).1 ∧ (sol t).1 ∈ Icc 0 1 ∧ (sol t).2 ∈ Icc 0 1 :=
  ⟨neg_le_neg_iff.mp <| ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    ((continuous_fst.comp_continuousOn hsol.continuousOn).const_mul s).neg
    (fun u hu ↦ ((m6s_deriv hsol hu).1.const_mul s).neg) le_rfl (fun u hu _ ↦ by
      have hm := (m6s_mem hp₀ hsol hu).1
      rw [neg_nonpos, show s * (m6s_vec s w ξ (sol u)).1 =
        s ^ 2 * (sol u).1 * (1 - (sol u).1) * (3 * (1 + w - ξ)) / (1 - ξ) by ring]
      have : 0 ≤ 1 - (sol u).1 := sub_nonneg.mpr hm.2; have := hm.1
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) t ht,
    m6s_mem hp₀ hsol ht⟩
theorem model6LeftDomain_positivelyInvariant_model6RegLeft {w ξ : ℝ} (hξ : ξ < 0)
    (hle : ξ ≤ 1 + w) : ODE.IsPositivelyInvariant (model6RegLeft w ξ) (model6LeftDomain ξ) :=
  fun _ hsol h0 _ ht ↦ by
    have m := m6s_inv_fst hξ hle (model6LeftDomain_subset_unitSquare hξ h0) (m6s_eqL ▸ hsol) ht
    exact ⟨m.2.1.1, (by linarith [m.1] : _ ≤ _).trans_lt h0.2.1, m.2.2⟩
theorem model6RightDomain_positivelyInvariant_model6RegRight {w ξ : ℝ} (hξ : ξ < 0)
    (hle : ξ ≤ 1 + w) : ODE.IsPositivelyInvariant (model6RegRight w ξ) (model6RightDomain ξ) :=
  fun _ hsol h0 _ ht ↦ by
    have m := m6s_inv_fst hξ hle (model6RightDomain_subset_unitSquare hξ h0) (m6s_eqR ▸ hsol) ht
    exact ⟨h0.1.trans_le (by linarith [m.1]), m.2.1.2, m.2.2⟩

/-! ### 2. Table 6 (`ξ < 0`) Critical Points `P₁`–`P₇`, Classification, and Parameters -/
/-- Critical point `P₁ = (0, 0)` (second-fluid dominated). -/
def model6P₁ : ℝ × ℝ := (0, 0)
theorem model6P₁_def : model6P₁ = (0, 0) := by rfl
/-- Critical point `P₂ = (1, 0)` (effective dark-matter dominated). -/
def model6P₂ : ℝ × ℝ := (1, 0)
theorem model6P₂_def : model6P₂ = (1, 0) := by rfl
/-- Critical point `P₃ = (0, 1)` (second-fluid dominated). -/
def model6P₃ : ℝ × ℝ := (0, 1)
theorem model6P₃_def : model6P₃ = (0, 1) := by rfl
/-- Critical point `P₄ = (1, 1)` (effective dark-matter dominated). -/
def model6P₄ : ℝ × ℝ := (1, 1)
theorem model6P₄_def : model6P₄ = (1, 1) := by rfl
/-- Critical line `P₅(z) = (0, z)` (`w = -1`, second-fluid dominated). -/
def model6P₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model6P₅_def : model6P₅ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model6P₅_apply (z : ℝ) : model6P₅ z = (0, z) := by rfl
/-- Critical line `P₆(x) = (x, 0)` (`ξ = 1 + w`, `x ≠ ξ / (ξ - 1)`). -/
def model6P₆ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model6P₆_def : model6P₆ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model6P₆_apply (x : ℝ) : model6P₆ x = (x, 0) := by rfl
/-- Critical line `P₇(x) = (x, 1)` (`ξ = 1 + w`, `x ≠ ξ / (ξ - 1)`). -/
def model6P₇ (x : ℝ) : ℝ × ℝ := (x, 1)
theorem model6P₇_def : model6P₇ = fun x : ℝ ↦ (x, 1) := by rfl
@[simp] theorem model6P₇_apply (x : ℝ) : model6P₇ x = (x, 1) := by rfl
theorem model6RegLeft_P₁ (w ξ : ℝ) : model6RegLeft w ξ model6P₁ = 0 := by
  simp [model6P₁_def]
theorem model6RegLeft_P₃ (w ξ : ℝ) : model6RegLeft w ξ model6P₃ = 0 := by
  simp [model6P₃_def]
theorem model6RegLeft_P₅ (ξ z : ℝ) : model6RegLeft (-1) ξ (model6P₅ z) = 0 := by simp
theorem model6RegLeft_P₆ {w ξ : ℝ} (h : ξ = 1 + w) (x : ℝ) :
    model6RegLeft w ξ (model6P₆ x) = 0 := by simp [h]
theorem model6RegLeft_P₇ {w ξ : ℝ} (h : ξ = 1 + w) (x : ℝ) :
    model6RegLeft w ξ (model6P₇ x) = 0 := by simp [h]
theorem model6RegRight_P₂ (w ξ : ℝ) : model6RegRight w ξ model6P₂ = 0 := by
  simp [model6P₂_def]
theorem model6RegRight_P₄ (w ξ : ℝ) : model6RegRight w ξ model6P₄ = 0 := by
  simp [model6P₄_def]
theorem model6RegRight_P₆ {w ξ : ℝ} (h : ξ = 1 + w) (x : ℝ) :
    model6RegRight w ξ (model6P₆ x) = 0 := by simp [h]
theorem model6RegRight_P₇ {w ξ : ℝ} (h : ξ = 1 + w) (x : ℝ) :
    model6RegRight w ξ (model6P₇ x) = 0 := by simp [h]
private lemma m6s_eq_zero_cases {s w ξ : ℝ} (hs : s ≠ 0) (hξ : ξ < 0) {x z : ℝ}
    (hx : ξ * (1 - x) + x ≠ 0) (heq : m6s_vec s w ξ (x, z) = 0) :
    (x = 0 ∧ (z = 0 ∨ z = 1 ∨ w = -1)) ∨ (x = 1 ∧ (z = 0 ∨ z = 1)) ∨
      (ξ = 1 + w ∧ (z = 0 ∨ z = 1)) := by
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, mul_eq_zero, hs,
    hξ.ne, OfNat.ofNat_ne_zero, (by linarith : 1 - ξ ≠ 0), false_or, or_false,
    sub_eq_zero] at heq
  rcases heq.1 with ((rfl | rfl) | hξw) <;> rcases heq.2 with (rfl | rfl) | hw <;> first
    | tauto | exact Or.inl ⟨rfl, Or.inr (Or.inr (by linarith))⟩ | (exfalso; nlinarith)
    | exact absurd (by nlinarith : ξ * (1 - x) + x = 0) hx
theorem model6RegLeft_eq_zero_iff_of_mem_leftDomain {w ξ : ℝ} (hξ : ξ < 0) {p : ℝ × ℝ}
    (hp : p ∈ model6LeftDomain ξ) : model6RegLeft w ξ p = 0 ↔ p = model6P₁ ∨ p = model6P₃ ∨
      (w = -1 ∧ p = model6P₅ p.2) ∨ (ξ = 1 + w ∧ (p = model6P₆ p.1 ∨ p = model6P₇ p.1)) := by
  refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h | h⟩) <;>
    ((try rw [h]); simp [model6P₁_def, model6P₃_def])⟩
  rcases p with ⟨x, z⟩; rcases m6s_eq_zero_cases (by norm_num) hξ (model6_denom_neg_of_mem_left hξ
    hp).ne (m6s_eqL ▸ heq) with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl | rfl⟩ <;> first
    | exact absurd hp.2.1 (not_lt_of_ge (model6SingX_mem_Ioo hξ).2.le)
    | simp [model6P₁_def, model6P₃_def]
theorem model6RegRight_eq_zero_iff_of_mem_rightDomain {w ξ : ℝ} (hξ : ξ < 0) {p : ℝ × ℝ}
    (hp : p ∈ model6RightDomain ξ) : model6RegRight w ξ p = 0 ↔ p = model6P₂ ∨ p = model6P₄ ∨
      (ξ = 1 + w ∧ (p = model6P₆ p.1 ∨ p = model6P₇ p.1)) := by
  refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl | ⟨rfl, h | h⟩) <;>
    ((try rw [h]); simp [model6P₂_def, model6P₄_def])⟩
  rcases p with ⟨x, z⟩; rcases m6s_eq_zero_cases (by norm_num) hξ (model6_denom_pos_of_mem_right
    hξ hp).ne' (m6s_eqR ▸ heq) with ⟨rfl, _⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> first
    | exact absurd hp.1 (not_lt_of_ge (model6SingX_mem_Ioo hξ).1.le)
    | simp [model6P₂_def, model6P₄_def]
/-- Table 6 (`ξ < 0`) cosmological parameters `(Ω_f, Ω_dm^eff, q)` and acceleration conditions
for `P₁`–`P₇`. -/
theorem model6_table6_neg_params {w ξ x_c z_c : ℝ} (hξ : ξ < 0) (hx : x_c ≠ model6SingX ξ) :
    (1 - model6P₁.1 = 1 ∧ model6P₁.1 = 0 ∧ model6Decel w ξ model6P₁.1 = (1 + 3 * w) / 2 ∧
      (model6Decel w ξ model6P₁.1 < 0 ↔ w < -(1 / 3))) ∧ (1 - model6P₂.1 = 0 ∧ model6P₂.1 = 1 ∧
      model6Decel w ξ model6P₂.1 = 3 * ξ / 2 - 1 ∧ (model6Decel w ξ model6P₂.1 < 0 ↔ ξ < 2 / 3) ∧
      model6Decel w ξ model6P₂.1 < 0) ∧ (1 - model6P₃.1 = 1 ∧ model6P₃.1 = 0 ∧ model6Decel w ξ
      model6P₃.1 = (1 + 3 * w) / 2 ∧ (model6Decel w ξ model6P₃.1 < 0 ↔ w < -(1 / 3))) ∧
    (1 - model6P₄.1 = 0 ∧ model6P₄.1 = 1 ∧ model6Decel w ξ model6P₄.1 = 3 * ξ / 2 - 1 ∧
      (model6Decel w ξ model6P₄.1 < 0 ↔ ξ < 2 / 3) ∧ model6Decel w ξ model6P₄.1 < 0) ∧
    (1 - (model6P₅ z_c).1 = 1 ∧ (model6P₅ z_c).1 = 0 ∧ model6Decel (-1) ξ (model6P₅ z_c).1 = -1) ∧
    (1 - (model6P₆ x_c).1 = 1 - x_c ∧ (model6P₆ x_c).1 = x_c ∧ (ξ = 1 + w → model6Decel w ξ
      (model6P₆ x_c).1 = (1 + 3 * w) / 2 ∧ (model6Decel w ξ (model6P₆ x_c).1 < 0 ↔ w < -(1 / 3))
      ∧ model6Decel w ξ (model6P₆ x_c).1 < 0)) ∧ (1 - (model6P₇ x_c).1 = 1 - x_c ∧
      (model6P₇ x_c).1 = x_c ∧ (ξ = 1 + w → model6Decel w ξ (model6P₇ x_c).1 = (1 + 3 * w) / 2 ∧
      (model6Decel w ξ (model6P₇ x_c).1 < 0 ↔ w < -(1 / 3)) ∧
      model6Decel w ξ (model6P₇ x_c).1 < 0)) := by
  have hq0 : ∀ w', model6Decel w' ξ 0 = (1 + 3 * w') / 2 := fun w' ↦ by
    rw [model6Decel_apply]; field_simp [hξ.ne]; ring
  have hq1 : model6Decel w ξ 1 = 3 * ξ / 2 - 1 := by rw [model6Decel_apply]; ring
  have hq6 : ξ = 1 + w → model6Decel w ξ x_c = (1 + 3 * w) / 2 := fun h ↦ by
    have hd := mul_ne_zero (by linarith : 1 - ξ ≠ 0) (sub_ne_zero.mpr hx)
    rw [← model6_denom_eq_sub (by linarith), h] at hd; rw [model6Decel_apply, h]
    field_simp [hd]; ring
  have hw : ∀ q w' : ℝ, q = (1 + 3 * w') / 2 → (q < 0 ↔ w' < -(1 / 3)) := fun _ _ h ↦
    h ▸ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [model6P₁_def, model6P₂_def, model6P₃_def, model6P₄_def, model6P₅_apply, model6P₆_apply,
    model6P₇_apply]
  refine ⟨⟨by norm_num, rfl, hq0 w, hw _ _ (hq0 w)⟩, ?_,
    ⟨by norm_num, rfl, hq0 w, hw _ _ (hq0 w)⟩, ?_,
    ⟨by norm_num, rfl, by rw [hq0]; norm_num⟩, ?_, ?_⟩ <;> first
    | exact ⟨by norm_num, rfl, hq1, hq1 ▸ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, by
        linarith⟩
    | exact ⟨rfl, rfl, fun h ↦ ⟨hq6 h, hw _ _ (hq6 h), by rw [hq6 h]; linarith⟩⟩

/-! ### 3. Table 6 Eigenvalues `φ_∓`, `ψ_±` and Jacobians (`P₁`–`P₇`) -/
/-- Table 6 eigenvalue `φ_+ = 3(1 + w)(1 + w(1 - x_c)) / (2w)` for `P₆` on `0 ≤ x < ξ/(ξ-1)`. -/
noncomputable def model6PhiPlus (w x : ℝ) : ℝ := 3 * (1 + w) * (1 + w * (1 - x)) / (2 * w)
theorem model6PhiPlus_def :
    model6PhiPlus = fun w x_c : ℝ ↦ 3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w) := by rfl
@[simp] theorem model6PhiPlus_apply (w x_c : ℝ) :
    model6PhiPlus w x_c = 3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w) := by rfl
/-- Table 6 eigenvalue `φ_- = -3(1 + w)(1 + w(1 - x_c)) / (2w)` for `P₆` on `ξ/(ξ-1) < x ≤ 1`. -/
noncomputable def model6PhiMinus (w x : ℝ) : ℝ := -(3 * (1 + w) * (1 + w * (1 - x)) / (2 * w))
theorem model6PhiMinus_def :
    model6PhiMinus = fun w x_c : ℝ ↦ -(3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w)) := by rfl
@[simp] theorem model6PhiMinus_apply (w x_c : ℝ) :
    model6PhiMinus w x_c = -(3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w)) := by rfl
/-- Table 6 eigenvalue `ψ_+ = 3(1 + w)(1 + w(1 - x_c)) / (2w)` for `P₇` on `ξ/(ξ-1) < x ≤ 1`. -/
noncomputable def model6PsiPlus (w x : ℝ) : ℝ := 3 * (1 + w) * (1 + w * (1 - x)) / (2 * w)
theorem model6PsiPlus_def :
    model6PsiPlus = fun w x_c : ℝ ↦ 3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w) := by rfl
@[simp] theorem model6PsiPlus_apply (w x_c : ℝ) :
    model6PsiPlus w x_c = 3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w) := by rfl
/-- Table 6 eigenvalue `ψ_- = -3(1 + w)(1 + w(1 - x_c)) / (2w)` for `P₇` on `0 ≤ x < ξ/(ξ-1)`. -/
noncomputable def model6PsiMinus (w x : ℝ) : ℝ := -(3 * (1 + w) * (1 + w * (1 - x)) / (2 * w))
theorem model6PsiMinus_def :
    model6PsiMinus = fun w x_c : ℝ ↦ -(3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w)) := by rfl
@[simp] theorem model6PsiMinus_apply (w x_c : ℝ) :
    model6PsiMinus w x_c = -(3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w)) := by rfl
private lemma m6s_1w_eq {w ξ x : ℝ} (h6 : ξ = 1 + w) (hξ : ξ ≠ 1) :
    1 + w * (1 - x) = (1 - ξ) * (x - model6SingX ξ) := by rw [← model6_denom_eq_sub hξ, h6]; ring
private lemma m6s_g₂_eq {s w ξ : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w) (p : ℝ × ℝ) :
    m6s_g₂ s w ξ p = 3 * ξ * (s * (p.1 - model6SingX ξ)) / 2 := by
  dsimp [m6s_g₂]; rw [m6s_1w_eq h6 (by linarith)]; field_simp [(by linarith : 1 - ξ ≠ 0)]

private lemma m6s_phi_neg {s w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hs : 0 < s * (model6SingX ξ - x_c)) :
    s * (3 * (1 + w) * (1 + w * (1 - x_c)) / (2 * w)) < 0 := by
  rw [m6s_1w_eq h6 (by linarith), show s * (3 * (1 + w) * ((1 - ξ) * (x_c - model6SingX ξ))
    / (2 * w)) = -((3 * (1 + w) * (1 - ξ)) * (s * (model6SingX ξ - x_c)) / (2 * w)) by ring,
    neg_lt_zero]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by nlinarith) hs) (by linarith)
theorem model6PhiPlus_neg_of_lt_singX {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hx : x_c < model6SingX ξ) : model6PhiPlus w x_c < 0 := by
  simpa using m6s_phi_neg (s := 1) hξ h6 (by linarith)
theorem model6PhiMinus_neg_of_singX_lt {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hx : model6SingX ξ < x_c) : model6PhiMinus w x_c < 0 := by
  simpa using m6s_phi_neg (s := -1) hξ h6 (by linarith)
theorem model6PsiMinus_pos_of_lt_singX {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hx : x_c < model6SingX ξ) : 0 < model6PsiMinus w x_c := by
  simpa [model6PsiMinus_apply, model6PhiPlus_apply] using model6PhiPlus_neg_of_lt_singX hξ h6 hx
theorem model6PsiPlus_pos_of_singX_lt {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hx : model6SingX ξ < x_c) : 0 < model6PsiPlus w x_c := by
  simpa [model6PsiPlus_apply, model6PhiMinus_apply] using model6PhiMinus_neg_of_singX_lt hξ h6 hx
private lemma m6s_tri_jac {s w ξ x z : ℝ} (a c d : ℝ)
    (ha : s * 3 * (1 - 2 * x) * (1 + w - ξ) / (1 - ξ) = a)
    (hc : -(s * 3 * ξ * w * z * (1 - z)) / (2 * (1 - ξ)) = c)
    (hd : s * 3 * ξ * (1 - 2 * z) * (1 + w * (1 - x)) / (2 * (1 - ξ)) = d) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; c, d]
    HasFDerivAt (m6s_vec s w ξ) (ODE.prodMatrixCLM M) (x, z) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (a : ℂ) ∨ μ = (d : ℂ) := by
  refine ⟨?_, charpoly_roots_of_diag_zero (M := !![a, 0; c, d]) (Or.inr rfl)⟩
  subst ha hc hd; refine hasFDerivAt_prodMatrixCLM ?_ ?_
  · simpa only [div_eq_mul_inv] using ((((hasFDerivAt_fst.const_mul (s * 3)).fun_mul
      (hasFDerivAt_fst.const_sub 1)).mul_const (1 + w - ξ)).mul_const ((1 - ξ)⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  · simpa only [div_eq_mul_inv] using ((((hasFDerivAt_snd.const_mul (s * 3 * ξ)).fun_mul
      (hasFDerivAt_snd.const_sub 1)).fun_mul (((hasFDerivAt_fst.const_sub 1).const_mul
      w).const_add 1)).mul_const ((2 * (1 - ξ))⁻¹)).congr_fderiv (ContinuousLinearMap.ext fun q ↦
      by simp; ring)
theorem hasFDerivAt_model6RegLeft (w ξ x z : ℝ) : let a := -(3 * (1 - 2 * x) * (1 + w - ξ) /
    (1 - ξ)); let c := 3 * ξ * w * z * (1 - z) / (2 * (1 - ξ)); let d := -(3 * ξ * (1 - 2 * z) *
    (1 + w * (1 - x)) / (2 * (1 - ξ))); HasFDerivAt (model6RegLeft w ξ)
    (ODE.prodMatrixCLM !![a, 0; c, d]) (x, z) :=
  m6s_eqL ▸ (m6s_tri_jac _ _ _ (by ring) (by ring) (by ring)).1
theorem hasFDerivAt_model6RegRight (w ξ x z : ℝ) : let a := 3 * (1 - 2 * x) * (1 + w - ξ) /
    (1 - ξ); let c := -(3 * ξ * w * z * (1 - z)) / (2 * (1 - ξ)); let d := 3 * ξ * (1 - 2 * z) *
    (1 + w * (1 - x)) / (2 * (1 - ξ)); HasFDerivAt (model6RegRight w ξ)
    (ODE.prodMatrixCLM !![a, 0; c, d]) (x, z) :=
  m6s_eqR ▸ (m6s_tri_jac _ _ _ (by ring) (by ring) (by ring)).1
private lemma m6s_jac67 {s w ξ x_c z : ℝ} (d : ℝ) (h6 : ξ = 1 + w) (hz : z = 0 ∨ z = 1)
    (hd : s * 3 * ξ * (1 - 2 * z) * (1 + w * (1 - x_c)) / (2 * (1 - ξ)) = d) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, d]
    HasFDerivAt (m6s_vec s w ξ) (ODE.prodMatrixCLM M) (x_c, z) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (d : ℂ) := by
  simpa only [Complex.ofReal_zero] using m6s_tri_jac (s := s) (w := w) (ξ := ξ) (x := x_c)
    (z := z) 0 0 d (by simp [h6]) (by rcases hz with rfl | rfl <;> simp) hd
/-- Table 6 (`ξ < 0`) Jacobians and characteristic roots on `model6LeftDomain`. -/
theorem model6Left_jacobians {w ξ : ℝ} (hξ : ξ ≠ 1) :
    (let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (1 + w - ξ) / (ξ - 1), 0; 0, 3 * (1 + w) * ξ /
      (2 * (ξ - 1))]; HasFDerivAt (model6RegLeft w ξ) (ODE.prodMatrixCLM M) model6P₁ ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (M 0 0 : ℂ) ∨ μ = (M 1 1 : ℂ)) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (1 + w - ξ) / (ξ - 1), 0; 0, -(3 * (1 + w) * ξ /
      (2 * (ξ - 1)))]; HasFDerivAt (model6RegLeft w ξ) (ODE.prodMatrixCLM M) model6P₃ ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (M 0 0 : ℂ) ∨ μ = (M 1 1 : ℂ)) ∧
    (∀ z_c : ℝ, let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * ξ / (1 - ξ), 0; -(3 * ξ * z_c *
      (1 - z_c) / (2 * (1 - ξ))), 0]; HasFDerivAt (model6RegLeft (-1) ξ) (ODE.prodMatrixCLM M)
      (model6P₅ z_c) ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (M 0 0 : ℂ) ∨
      μ = 0) ∧
    (∀ x_c : ℝ, ξ = 1 + w → w ≠ 0 →
      (let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, model6PhiPlus w x_c]; HasFDerivAt
        (model6RegLeft w ξ) (ODE.prodMatrixCLM M) (model6P₆ x_c) ∧ ∀ μ : ℂ, (M.map
        Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (model6PhiPlus w x_c : ℂ)) ∧
      (let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, model6PsiMinus w x_c]; HasFDerivAt
        (model6RegLeft w ξ) (ODE.prodMatrixCLM M) (model6P₇ x_c) ∧ ∀ μ : ℂ, (M.map
        Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (model6PsiMinus w x_c : ℂ))) := by
  have h1ξ := sub_ne_zero.mpr hξ.symm; have hξ1 := sub_ne_zero.mpr hξ
  simp only [m6s_eqL, model6P₁_def, model6P₃_def]
  refine ⟨m6s_tri_jac _ 0 _ (by field_simp [h1ξ, hξ1]; ring) (by ring)
      (by field_simp [h1ξ, hξ1]; ring), m6s_tri_jac _ 0 _ (by field_simp [h1ξ, hξ1]; ring)
      (by ring) (by field_simp [h1ξ, hξ1]; ring), fun z_c ↦ by
    simpa [model6P₅_apply, Complex.ofReal_zero] using m6s_tri_jac (s := -1) (w := -1) (ξ := ξ)
      (x := 0) (z := z_c) (3 * ξ / (1 - ξ)) (-(3 * ξ * z_c * (1 - z_c) / (2 * (1 - ξ)))) 0
      (by ring) (by ring) (by ring), fun x_c h6 hw ↦
    ⟨m6s_jac67 _ h6 (Or.inl rfl) (by rw [h6, model6PhiPlus_apply]; field_simp [hw]; ring),
      m6s_jac67 _ h6 (Or.inr rfl) (by rw [h6, model6PsiMinus_apply]; field_simp [hw]; ring)⟩⟩
/-- Table 6 (`ξ < 0`) Jacobians and characteristic roots on `model6RightDomain`. -/
theorem model6Right_jacobians {w ξ : ℝ} (hξ : ξ ≠ 1) :
    (let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (1 + w - ξ) / (ξ - 1), 0; 0, 3 * ξ /
      (2 * (1 - ξ))]; HasFDerivAt (model6RegRight w ξ) (ODE.prodMatrixCLM M) model6P₂ ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (M 0 0 : ℂ) ∨ μ = (M 1 1 : ℂ)) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (1 + w - ξ) / (ξ - 1), 0; 0, 3 * ξ /
      (2 * (ξ - 1))]; HasFDerivAt (model6RegRight w ξ) (ODE.prodMatrixCLM M) model6P₄ ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (M 0 0 : ℂ) ∨ μ = (M 1 1 : ℂ)) ∧
    (∀ x_c : ℝ, ξ = 1 + w → w ≠ 0 →
      (let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, model6PhiMinus w x_c]; HasFDerivAt
        (model6RegRight w ξ) (ODE.prodMatrixCLM M) (model6P₆ x_c) ∧ ∀ μ : ℂ, (M.map
        Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (model6PhiMinus w x_c : ℂ)) ∧
      (let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, model6PsiPlus w x_c]; HasFDerivAt
        (model6RegRight w ξ) (ODE.prodMatrixCLM M) (model6P₇ x_c) ∧ ∀ μ : ℂ, (M.map
        Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (model6PsiPlus w x_c : ℂ))) := by
  have h1ξ := sub_ne_zero.mpr hξ.symm; have hξ1 := sub_ne_zero.mpr hξ
  simp only [m6s_eqR, model6P₂_def, model6P₄_def]
  refine ⟨m6s_tri_jac _ 0 _ (by field_simp [h1ξ, hξ1]; ring) (by ring)
      (by field_simp [h1ξ]; ring),
    m6s_tri_jac _ 0 _ (by field_simp [h1ξ, hξ1]; ring) (by ring) (by field_simp [h1ξ, hξ1]; ring),
    fun x_c h6 hw ↦
    ⟨m6s_jac67 _ h6 (Or.inl rfl) (by rw [h6, model6PhiMinus_apply]; field_simp [hw]; ring),
      m6s_jac67 _ h6 (Or.inr rfl) (by rw [h6, model6PsiPlus_apply]; field_simp [hw]; ring)⟩⟩

/-! ### 4. Local Stability and Subdomain Instability (`P₁`–`P₇`) -/
private lemma m6s_bp {x₀ z₀ x z δ : ℝ} (hx : x ∈ ball x₀ δ) (hz : z ∈ ball z₀ δ) :
    (x, z) ∈ ball (x₀, z₀) δ :=
  mem_ball_iff_norm.mpr (max_lt (mem_ball_iff_norm.mp hx) (mem_ball_iff_norm.mp hz))
private lemma m6s_cb_x {x₀ z₀ r : ℝ} {p : ℝ × ℝ} (hp : p ∈ closedBall (x₀, z₀) r) :
    |p.1 - x₀| ≤ r := (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
private lemma m6s_b01 {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    min (δ / 2) a ∈ ball (0 : ℝ) δ ∧ 1 - min (δ / 2) a ∈ ball (1 : ℝ) δ :=
  have h : |min (δ / 2) a| < δ := abs_lt.mpr ⟨by linarith [lt_min (half_pos hδ) ha],
    (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  ⟨by simpa [Real.dist_eq] using h, by simpa [Real.dist_eq] using h⟩
private lemma m6s_half_b1 {δ : ℝ} (hδ : 0 < δ) : 1 - min (δ / 2) (1 / 2) ∈ ball (1 : ℝ) δ ∧
    1 - min (δ / 2) (1 / 2) ∈ Ico (1 / 2 : ℝ) 1 :=
  ⟨(m6s_b01 hδ (by norm_num)).2, by linarith [min_le_right (δ / 2) (1 / 2)],
    by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]⟩
private lemma m6s_elip (c : ℝ) : LocallyLipschitzOn univ (fun z : ℝ ↦ c * z * (1 - z)) :=
  locallyLipschitzOn_univ_of_contDiff (by fun_prop)
private lemma m6s_edge_z1 {f : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {x₀ : ℝ} (c : ℝ) (hc : c < 0)
    (hedge : ∀ z, f (x₀, z) = (0, c * z * (1 - z)))
    (hmem : ∀ z ∈ Ico (1 / 2 : ℝ) 1, (x₀, z) ∈ S) : ¬ ODE.IsLyapunovStableIn f S (x₀, 1) :=
  not_isLyapunovStableIn_edge_z_sub (by norm_num : (0 : ℝ) < 1 / 2) (m6s_elip c) hedge
    (fun z hz h1 ↦ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (by linarith
      [(abs_le.mp (mem_closedBall_iff_norm.mp hz)).1])) (sub_pos.mpr h1))
    fun δ hδ ↦ have h := m6s_half_b1 hδ; ⟨_, h.1, hmem _ h.2, h.2.2⟩
private lemma m6s_left_x_add {w ξ z₀ : ℝ} (hξ : ξ < 0) (hlt : 1 + w < ξ) (hz0 : 0 ≤ z₀)
    (hz1 : z₀ ≤ 1) : ¬ ODE.IsLyapunovStableIn (model6RegLeft w ξ) (model6LeftDomain ξ)
      (0, z₀) := not_isLyapunovStableIn_chetaev_x_add isOpen_univ (by norm_num : (0 : ℝ) < 1 / 2)
  (subset_univ _) (locallyLipschitzOn_model6RegLeft w ξ) (fun p hp hp1 ↦ by
    have hle : p.1 ≤ 1 / 2 := by simpa using (abs_le.mp (m6s_cb_x hp)).2
    rw [model6RegLeft_apply]; exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
      (by linarith) (by linarith)) (by linarith)) (by linarith))
  fun δ hδ ↦ have hs := half_pos (model6SingX_mem_Ioo hξ).1; have hm := lt_min (half_pos hδ) hs
    ⟨(_, z₀), ⟨m6s_bp (m6s_b01 hδ hs).1 (mem_ball_self hδ),
      ⟨hm.le, (min_le_right _ _).trans_lt (half_lt_self (model6SingX_mem_Ioo hξ).1),
        hz0, hz1⟩⟩, hm⟩
private lemma m6s_stab_P₆ {s w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hsign : 0 < s * (x_c - model6SingX ξ)) : ODE.IsLyapunovStable (m6s_vec s w ξ) (x_c, 0) := by
  let gz : ℝ × ℝ → ℝ := fun p ↦ -(1 - p.2) * m6s_g₂ s w ξ p
  have hgz0 : 0 < gz (x_c, 0) := by
    dsimp [gz]; rw [m6s_g₂_eq hξ h6]; exact mul_pos_of_neg_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hsign) (by norm_num))
  obtain ⟨r₁, hr₁, hm⟩ := Metric.mem_nhds_iff.mp ((((continuous_const.sub continuous_snd).neg).mul
    (m6s_g₂_cont s w ξ)).continuousAt.eventually (Ioi_mem_nhds (half_lt_self hgz0)))
  exact isLyapunovStable_center_z (by simp [h6]) (half_pos hr₁) (half_pos hgz0) le_rfl
    fun p hp ↦ ⟨⟨gz p, by rw [m6s_snd]; dsimp [gz]; ring,
      (hm ((mem_closedBall.mp hp).trans_lt (half_lt_self hr₁))).le⟩, by simp [h6]⟩
private lemma m6s_not_stab_P₇ {s w ξ x_c : ℝ} {S : Set (ℝ × ℝ)} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hs : s = -1 ∨ s = 1) (hsign : 0 < s * (x_c - model6SingX ξ))
    (hS : ∀ z ∈ Ico (1 / 2 : ℝ) 1, (x_c, z) ∈ S) :
    ¬ ODE.IsLyapunovStableIn (m6s_vec s w ξ) S (x_c, 1) :=
  not_isLyapunovStableIn_chetaev_z_sub isOpen_univ (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (half_pos hsign)) (subset_univ _) (m6s_wp s w ξ).2.1 (fun p hp hp2 ↦ by
    have hpz : -(1 / 2 : ℝ) ≤ p.2 - 1 := by simpa using (abs_le.mp (((le_max_right _ _).trans
      (mem_closedBall_iff_norm.mp hp)).trans (min_le_left _ _))).1
    have hpx := abs_le.mp ((m6s_cb_x hp).trans (min_le_right _ _))
    have hps : 0 < s * (p.1 - model6SingX ξ) := by rcases hs with rfl | rfl <;> linarith
    rw [m6s_snd, m6s_g₂_eq hξ h6]; exact mul_neg_of_pos_of_neg (by nlinarith)
      (div_neg_of_neg_of_pos (by nlinarith) (by norm_num)))
    fun δ hδ ↦ have h := m6s_half_b1 hδ; ⟨(x_c, _), ⟨m6s_bp (mem_ball_self hδ) h.1, hS _ h.2⟩,
      h.2.2⟩
theorem model6Left_P₅_isLyapunovStable {ξ : ℝ} (hξ : ξ < 0) (z_c : ℝ) :
    ODE.IsLyapunovStable (model6RegLeft (-1) ξ) (model6P₅ z_c) :=
  let k := -3 * ξ / (2 * (1 - ξ)); have hk : 0 < k := div_pos (by linarith) (by linarith)
  isLyapunovStable_center_x (model6RegLeft_P₅ ξ z_c) (by norm_num : (0 : ℝ) < 1 / 2) hk
    (mul_nonneg hk.le (sq_nonneg (|z_c| + 2))) fun p hp ↦ by
      have hx : p.1 ≤ 1 / 2 := by simpa using (abs_le.mp (m6s_cb_x hp)).2
      have hz := abs_le.mp (show |p.2 - z_c| ≤ 1 / 2 by
        simpa using (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp))
      have h1 : |p.2| ≤ |z_c| + 1 / 2 := abs_le.mpr
        ⟨by linarith [hz.1, neg_abs_le z_c], by linarith [hz.2, le_abs_self z_c]⟩
      have h2 : |1 - p.2| ≤ |z_c| + 2 := abs_le.mpr
        ⟨by linarith [abs_le.mp h1], by linarith [abs_le.mp h1]⟩
      refine ⟨⟨-3 * ξ * (1 - p.1) / (1 - ξ), by simp; ring, by
        rw [show -3 * ξ * (1 - p.1) / (1 - ξ) = k * (2 * (1 - p.1)) by
          dsimp [k]; field_simp [(by linarith : 1 - ξ ≠ 0)]]
        exact le_mul_of_one_le_right hk.le (by linarith)⟩, ?_⟩
      rw [show (model6RegLeft (-1) ξ p).2 = k * (p.2 * (1 - p.2)) * (p.1 - (model6P₅ z_c).1)
        by simp [k]; ring, abs_mul, abs_mul, abs_of_nonneg hk.le, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith [abs_nonneg p.2, abs_nonneg (1 - p.2)]) hk.le) (abs_nonneg _)
theorem model6Left_P₆_isLyapunovStable {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hxs : x_c < model6SingX ξ) : ODE.IsLyapunovStable (model6RegLeft w ξ) (model6P₆ x_c) :=
  m6s_eqL ▸ model6P₆_apply x_c ▸ m6s_stab_P₆ hξ h6 (by linarith)
theorem model6Right_P₆_isLyapunovStable {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hxs : model6SingX ξ < x_c) : ODE.IsLyapunovStable (model6RegRight w ξ) (model6P₆ x_c) :=
  m6s_eqR ▸ model6P₆_apply x_c ▸ m6s_stab_P₆ hξ h6 (by linarith)
theorem model6Left_P₁_isLocallyAsymptoticallyStable {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w)
    (hw : w < -1) : ODE.IsLocallyAsymptoticallyStable (model6RegLeft w ξ) model6P₁ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model6RegLeft_P₁ w ξ) (model6Left_jacobians
    (by linarith)).1.1 (Or.inl rfl) (div_neg_of_pos_of_neg (by linarith) (by linarith))
    (div_neg_of_pos_of_neg (by nlinarith) (by linarith))
theorem model6Left_P₁_isLyapunovStable {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ ≤ 1 + w) (hw : w ≤ -1) :
    ODE.IsLyapunovStable (model6RegLeft w ξ) model6P₁ := h1.lt_or_eq.elim (fun hlt ↦
  hw.lt_or_eq.elim (fun hwl ↦ (model6Left_P₁_isLocallyAsymptoticallyStable hξ hlt
    hwl).isLyapunovStable) fun heq ↦ heq ▸ model6P₁_def ▸ model6P₅_apply 0 ▸
    model6Left_P₅_isLyapunovStable hξ 0) fun heq ↦ model6P₁_def ▸ model6P₆_apply 0 ▸
    model6Left_P₆_isLyapunovStable hξ heq (model6SingX_mem_Ioo hξ).1
theorem model6Left_P₁_not_isLyapunovStableIn {w ξ : ℝ} (hξ : ξ < 0) (h : 1 + w < ξ ∨ -1 < w) :
    ¬ ODE.IsLyapunovStableIn (model6RegLeft w ξ) (model6LeftDomain ξ) model6P₁ :=
  model6P₁_def ▸ h.elim (fun hlt ↦ m6s_left_x_add hξ hlt le_rfl zero_le_one) fun hw ↦
    not_isLyapunovStableIn_edge_z_add (by norm_num : (0 : ℝ) < 1 / 2)
      (m6s_elip (-3 * ξ * (1 + w) / (2 * (1 - ξ)))) (fun z ↦ by ext <;> simp; ring)
      (fun z hz h0 ↦ mul_pos (mul_pos (div_pos (by nlinarith) (by linarith)) h0)
        (by linarith [(abs_le.mp (mem_closedBall_iff_norm.mp hz)).2]))
      fun δ hδ ↦ have hm := lt_min (half_pos hδ) (by norm_num)
        ⟨min (δ / 2) (1 / 2), (m6s_b01 hδ (by norm_num)).1, ⟨le_rfl, (model6SingX_mem_Ioo hξ).1,
          hm.le, (min_le_right _ _).trans (by norm_num)⟩, hm⟩
theorem model6Left_P₃_isLocallyAsymptoticallyStable {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w)
    (hw : -1 < w) : ODE.IsLocallyAsymptoticallyStable (model6RegLeft w ξ) model6P₃ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model6RegLeft_P₃ w ξ) (model6Left_jacobians
    (by linarith)).2.1.1 (Or.inl rfl) (div_neg_of_pos_of_neg (mul_pos (by norm_num)
    (sub_pos.mpr h1)) (by linarith)) (neg_neg_of_pos (div_pos_of_neg_of_neg (by nlinarith)
    (by linarith)))
theorem model6Left_P₃_isLyapunovStable {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w) (hw : -1 ≤ w) :
    ODE.IsLyapunovStable (model6RegLeft w ξ) model6P₃ :=
  hw.lt_or_eq.elim (fun hgt ↦ (model6Left_P₃_isLocallyAsymptoticallyStable hξ h1
    hgt).isLyapunovStable) fun heq ↦ heq ▸ model6P₃_def ▸ model6P₅_apply 1 ▸
    model6Left_P₅_isLyapunovStable hξ 1
theorem model6Left_P₃_not_isLyapunovStableIn {w ξ : ℝ} (hξ : ξ < 0) (h : 1 + w < ξ ∨ w < -1) :
    ¬ ODE.IsLyapunovStableIn (model6RegLeft w ξ) (model6LeftDomain ξ) model6P₃ :=
  model6P₃_def ▸ h.elim (fun hlt ↦ m6s_left_x_add hξ hlt zero_le_one le_rfl) fun hw ↦
    m6s_edge_z1 (-3 * ξ * (1 + w) / (2 * (1 - ξ))) (div_neg_of_neg_of_pos (by nlinarith)
      (by linarith)) (fun z ↦ by ext <;> simp; ring) fun z hz ↦
      ⟨le_rfl, (model6SingX_mem_Ioo hξ).1, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1, hz.2.le⟩
theorem model6Right_P₂_isLocallyAsymptoticallyStable {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w) :
    ODE.IsLocallyAsymptoticallyStable (model6RegRight w ξ) model6P₂ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model6RegRight_P₂ w ξ) (model6Right_jacobians
    (by linarith)).1.1 (Or.inl rfl) (div_neg_of_pos_of_neg (by linarith) (by linarith))
    (div_neg_of_neg_of_pos (by linarith) (by linarith))
theorem model6Right_P₂_isLyapunovStable {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ ≤ 1 + w) :
    ODE.IsLyapunovStable (model6RegRight w ξ) model6P₂ :=
  h1.lt_or_eq.elim (fun hlt ↦ (model6Right_P₂_isLocallyAsymptoticallyStable hξ
    hlt).isLyapunovStable) fun heq ↦ model6P₂_def ▸ model6P₆_apply 1 ▸
    model6Right_P₆_isLyapunovStable hξ heq (model6SingX_mem_Ioo hξ).2
theorem model6Right_P₂_not_isLyapunovStableIn {w ξ : ℝ} (hξ : ξ < 0) (h1 : 1 + w < ξ) :
    ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₂ :=
  model6P₂_def ▸ have hs1 := half_pos (sub_pos.mpr (model6SingX_mem_Ioo hξ).2)
  not_isLyapunovStableIn_chetaev_x_sub isOpen_univ (by norm_num : (0 : ℝ) < 1 / 2)
    (subset_univ _) (locallyLipschitzOn_model6RegRight w ξ) (fun p hp hp1 ↦ by
      have hge : -(1 / 2 : ℝ) ≤ p.1 - 1 := by simpa using (abs_le.mp (m6s_cb_x hp)).1
      rw [model6RegRight_apply]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos
        (by linarith) (sub_pos.mpr hp1)) (by linarith)) (by linarith))
    fun δ hδ ↦ have hm := lt_min (half_pos hδ) hs1
      ⟨(1 - min (δ / 2) ((1 - model6SingX ξ) / 2), 0), ⟨m6s_bp (m6s_b01 hδ hs1).2
        (mem_ball_self hδ), ⟨by linarith [min_le_right (δ / 2) ((1 - model6SingX ξ) / 2)],
          by linarith, le_rfl, zero_le_one⟩⟩, by dsimp; linarith⟩
theorem model6Right_P₄_not_isLyapunovStableIn (w : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₄ :=
  model6P₄_def ▸ m6s_edge_z1 (3 * ξ / (2 * (1 - ξ))) (div_neg_of_neg_of_pos (by linarith)
    (by linarith)) (fun z ↦ by ext <;> simp; ring) fun z hz ↦
    ⟨(model6SingX_mem_Ioo hξ).2, le_rfl, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1, hz.2.le⟩
theorem model6Right_P₄_not_isLyapunovStable (w : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ¬ ODE.IsLyapunovStable (model6RegRight w ξ) model6P₄ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (model6P₄_def ▸ mem_model6RightDomain_iff.mpr
    ⟨(model6SingX_mem_Ioo hξ).2, le_rfl, zero_le_one, le_rfl⟩)
    (model6Right_P₄_not_isLyapunovStableIn w hξ)
theorem model6Left_P₇_not_isLyapunovStableIn {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hx0 : 0 ≤ x_c) (hxs : x_c < model6SingX ξ) :
    ¬ ODE.IsLyapunovStableIn (model6RegLeft w ξ) (model6LeftDomain ξ) (model6P₇ x_c) :=
  m6s_eqL ▸ model6P₇_apply x_c ▸ m6s_not_stab_P₇ hξ h6 (Or.inl rfl) (by linarith)
    fun _ hz ↦ ⟨hx0, hxs, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1, hz.2.le⟩
theorem model6Right_P₇_not_isLyapunovStableIn {w ξ x_c : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w)
    (hxs : model6SingX ξ < x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) (model6P₇ x_c) :=
  m6s_eqR ▸ model6P₇_apply x_c ▸ m6s_not_stab_P₇ hξ h6 (Or.inr rfl) (by linarith)
    fun _ hz ↦ ⟨hxs, hx1, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1, hz.2.le⟩

/-! ### 5. Global Phase-Space Attractors and `w = -1` Conserved Integral (`ξ < 0`) -/
private lemma m6s_pos_Ici {y g : ℝ → ℝ} (hy0 : 0 < y 0) (hyc : ContinuousOn y (Ici 0))
    (hgc : ContinuousOn g (Ici 0)) (hyd : ∀ u ≥ 0, HasDerivWithinAt y (y u * g u) (Ici u) u)
    {t : ℝ} (ht : 0 ≤ t) : 0 < y t := pos_on_Icc_of_hasDerivWithinAt_mul ht
  (hyc.mono Icc_subset_Ici_self) (hgc.mono Icc_subset_Ici_self) (fun _ hu ↦ hyd _ hu.1)
  hy0 t ⟨ht, le_rfl⟩
private lemma m6s_z_pos {s w ξ : ℝ} {p₀ : ℝ × ℝ} (hz0 : 0 < p₀.2) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (m6s_vec s w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    0 < (sol t).2 := let sz := continuous_snd.comp_continuousOn hsol.continuousOn
  m6s_pos_Ici (by simpa [hsol.apply_zero] using hz0) sz (((continuousOn_const (c := (1 : ℝ))).sub
    sz).fun_mul ((m6s_g₂_cont s w ξ).comp_continuousOn hsol.continuousOn)) (fun _ hu ↦
    (m6s_deriv hsol hu).2.congr_deriv (by simp; ring)) ht
private lemma m6s_z_lt1 {s w ξ : ℝ} {p₀ : ℝ × ℝ} (hz1 : p₀.2 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (m6s_vec s w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).2 < 1 := let sz := continuous_snd.comp_continuousOn hsol.continuousOn
  sub_pos.mp <| m6s_pos_Ici (y := fun u ↦ 1 - (sol u).2) (by rw [hsol.apply_zero]; linarith)
    ((continuousOn_const (c := (1 : ℝ))).sub sz) (sz.neg.fun_mul ((m6s_g₂_cont s w
      ξ).comp_continuousOn hsol.continuousOn)) (fun _ hu ↦ ((m6s_deriv hsol hu).2.const_sub
      1).congr_deriv (by simp; ring)) ht
private lemma m6s_left_fst0 {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ model6LeftDomain ξ) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegLeft w ξ) univ p₀ sol) :
    Tendsto (fun t ↦ (sol t).1) atTop (𝓝 0) := tendsto_zero_of_logistic_le
  (c := 3 * (1 + w - ξ) / (1 - ξ)) (div_pos (by linarith) (by linarith))
  (hsol.apply_zero ▸ hp₀.2.1.trans (model6SingX_mem_Ioo hξ).2) (fun _ ht ↦
    (m6s_mem (model6LeftDomain_subset_unitSquare hξ hp₀) (m6s_eqL ▸ hsol) ht).1)
  (continuous_fst.comp_continuousOn hsol.continuousOn) (fun _ ht ↦ (m6s_deriv hsol ht).1)
  fun _ _ ↦ by rw [model6RegLeft_apply]; exact le_of_eq (by ring)
private lemma m6s_const0 {y : ℝ → ℝ} (hyc : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y 0 (Ici t) t) {t : ℝ} (ht : 0 ≤ t) : y t = y 0 :=
  le_antisymm (ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hyc hyd le_rfl (fun _ _ _ ↦ le_rfl)
      t ht) (neg_le_neg_iff.mp <| ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hyc.neg
      (fun s hs ↦ (hyd s hs).neg.congr_deriv neg_zero) le_rfl (fun _ _ _ ↦ le_rfl) t ht)
private lemma m6s_snd_to0 {s w ξ x₀ : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) (hz1 : p₀.2 < 1)
    {sol : ℝ → ℝ × ℝ} (hsol : ODE.IsGlobalForwardODESol (m6s_vec s w ξ) univ p₀ sol)
    (hx : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 x₀))
    (hc : 0 < -(s * 3 * ξ * (1 + w * (1 - x₀))) / (2 * (1 - ξ))) :
    Tendsto (fun t ↦ (sol t).2) atTop (𝓝 0) := tendsto_zero_of_logistic_affine_le
  (err := fun t ↦ -(s * 3 * ξ * w / (2 * (1 - ξ))) * ((sol t).1 - x₀)) hc
  (fun _ ht ↦ (m6s_mem hp₀ hsol ht).2.1) (fun _ ht ↦ m6s_z_lt1 hz1 hsol ht)
  (continuous_snd.comp_continuousOn hsol.continuousOn) (fun _ ht ↦ (m6s_deriv hsol ht).2)
  (fun _ _ ↦ le_of_eq (by ring)) <| by
    simpa only [sub_self, mul_zero] using
      (hx.sub_const x₀).const_mul (-(s * 3 * ξ * w / (2 * (1 - ξ))))
theorem model6Left_globalAttractor_P₁ {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w) (hw : w < -1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ico 0 (model6SingX ξ) ×ˢ Ico 0 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegLeft w ξ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model6P₁) := by
  have hpL : p₀ ∈ model6LeftDomain ξ := ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1, hp₀.2.2.le⟩
  have hx := m6s_left_fst0 hξ h1 hpL hsol; rw [m6s_eqL] at hsol
  exact model6P₁_def ▸ hx.prodMk_nhds (m6s_snd_to0 (model6LeftDomain_subset_unitSquare hξ hpL)
    hp₀.2.2 hsol hx (div_pos (by nlinarith) (by linarith)))
theorem model6Left_P₁_isGloballyAsymptoticallyStableIn {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w)
    (hw : w < -1) : ODE.IsGloballyAsymptoticallyStableIn (model6RegLeft w ξ)
      (Ico 0 (model6SingX ξ) ×ˢ Ico 0 1) model6P₁ :=
  ⟨⟨⟨le_rfl, (model6SingX_mem_Ioo hξ).1⟩, ⟨le_rfl, zero_lt_one⟩⟩, model6Left_P₁_isLyapunovStable
    hξ h1.le hw.le, fun _ hsol hx0 ↦ model6Left_globalAttractor_P₁ hξ h1 hw hx0 hsol⟩
theorem model6Left_globalAttractor_P₃ {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w) (hw : -1 < w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ico 0 (model6SingX ξ) ×ˢ Ioc 0 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegLeft w ξ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model6P₃) := by
  have hpL : p₀ ∈ model6LeftDomain ξ := ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1.le, hp₀.2.2⟩
  have hx := m6s_left_fst0 hξ h1 hpL hsol; rw [m6s_eqL] at hsol
  exact model6P₃_def ▸ hx.prodMk_nhds (tendsto_one_of_logistic_affine_ge
    (c := -(3 * ξ * (1 + w)) / (2 * (1 - ξ))) (err := fun t ↦ 3 * ξ * w / (2 * (1 - ξ)) *
      (sol t).1) (div_pos (by nlinarith) (by linarith)) (fun _ ht ↦ m6s_z_pos hp₀.2.1 hsol ht)
    (fun _ ht ↦ (m6s_mem (model6LeftDomain_subset_unitSquare hξ hpL) hsol ht).2.2)
    (continuous_snd.comp_continuousOn hsol.continuousOn) (fun _ ht ↦ (m6s_deriv hsol ht).2)
    (fun _ _ ↦ le_of_eq (by ring)) (by simpa only [mul_zero] using hx.const_mul _))
theorem model6Left_P₃_isGloballyAsymptoticallyStableIn {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w)
    (hw : -1 < w) : ODE.IsGloballyAsymptoticallyStableIn (model6RegLeft w ξ)
      (Ico 0 (model6SingX ξ) ×ˢ Ioc 0 1) model6P₃ :=
  ⟨⟨⟨le_rfl, (model6SingX_mem_Ioo hξ).1⟩, ⟨zero_lt_one, le_rfl⟩⟩, model6Left_P₃_isLyapunovStable
    hξ h1 hw.le, fun _ hsol hx0 ↦ model6Left_globalAttractor_P₃ hξ h1 hw hx0 hsol⟩
theorem model6Right_globalAttractor_P₂ {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc (model6SingX ξ) 1 ×ˢ Ico 0 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegRight w ξ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model6P₂) := by
  rw [m6s_eqR] at hsol
  have hsq := model6RightDomain_subset_unitSquare hξ ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1, hp₀.2.2.le⟩
  have hx : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 1) := tendsto_one_of_logistic_ge
    (c := 3 * (1 + w - ξ) / (1 - ξ)) (div_pos (by linarith) (by linarith))
    (hsol.apply_zero ▸ (model6SingX_mem_Ioo hξ).1.trans hp₀.1.1) (fun _ ht ↦ (m6s_mem hsq hsol
      ht).1) (continuous_fst.comp_continuousOn hsol.continuousOn) (fun _ ht ↦ (m6s_deriv hsol
      ht).1) fun _ _ ↦ le_of_eq (by ring)
  exact model6P₂_def ▸ hx.prodMk_nhds (m6s_snd_to0 hsq hp₀.2.2 hsol hx
    (div_pos (by linarith) (by linarith)))
theorem model6Right_P₂_isGloballyAsymptoticallyStableIn {w ξ : ℝ} (hξ : ξ < 0) (h1 : ξ < 1 + w) :
    ODE.IsGloballyAsymptoticallyStableIn (model6RegRight w ξ)
      (Ioc (model6SingX ξ) 1 ×ˢ Ico 0 1) model6P₂ :=
  ⟨⟨⟨(model6SingX_mem_Ioo hξ).2, le_rfl⟩, ⟨le_rfl, zero_lt_one⟩⟩, model6Right_P₂_isLyapunovStable
    hξ h1.le, fun _ hsol hx0 ↦ model6Right_globalAttractor_P₂ hξ h1 hx0 hsol⟩
/-- Case `w = -1`, `ξ < 0`: `(z / (1 - z)) / √(1 - x)` is an exact conserved first integral on
`Ico 0 (model6SingX ξ) ×ˢ Ioo 0 1`, and trajectories converge to `(0, z_∞)` on `P₅`. -/
theorem model6Left_converge_P₅_of_w_eq_neg_one {ξ : ℝ} (hξ : ξ < 0) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico 0 (model6SingX ξ) ×ˢ Ioo 0 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegLeft (-1) ξ) univ p₀ sol) :
    let C₀ : ℝ := (p₀.2 / (1 - p₀.2)) / Real.sqrt (1 - p₀.1); let z_inf : ℝ := C₀ / (1 + C₀)
    (∀ t ≥ 0, ((sol t).2 / (1 - (sol t).2)) / Real.sqrt (1 - (sol t).1) = C₀) ∧
    z_inf ∈ Ioo 0 1 ∧ p₀.2 ≤ z_inf ∧ (0 < p₀.1 → p₀.2 < z_inf) ∧
    Tendsto sol atTop (𝓝 (model6P₅ z_inf)) := by
  intro C₀ z_inf
  have hpL : p₀ ∈ model6LeftDomain ξ := ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1.le, hp₀.2.2.le⟩
  have hx1 : ∀ t ≥ 0, 0 < 1 - (sol t).1 := fun t ht ↦ sub_pos.mpr <|
    (model6LeftDomain_positivelyInvariant_model6RegLeft (w := -1) hξ (by linarith) sol
      (by rwa [hsol.apply_zero]) (hsol.apply_zero.symm ▸ hpL) t ht).2.1.trans
      (model6SingX_mem_Ioo hξ).2
  have hz1 : ∀ t ≥ 0, 0 < 1 - (sol t).2 :=
    fun _ ht ↦ sub_pos.mpr (m6s_z_lt1 hp₀.2.2 (m6s_eqL ▸ hsol) ht)
  have hx := m6s_left_fst0 hξ (by linarith) hpL hsol
  have hrt : ∀ u ≥ 0, Real.sqrt (1 - (sol u).1) ≠ 0 :=
    fun u hu ↦ (Real.sqrt_pos.mpr (hx1 u hu)).ne'
  have hIc : ∀ t ≥ 0, (sol t).2 / (1 - (sol t).2) / Real.sqrt (1 - (sol t).1) = C₀ :=
    fun t ht ↦ by
      have hcs := continuous_snd.comp_continuousOn hsol.continuousOn
      simpa [C₀, hsol.apply_zero] using m6s_const0 (y := fun u ↦ (sol u).2 / (1 - (sol u).2) /
        Real.sqrt (1 - (sol u).1)) ((hcs.div (continuousOn_const.sub hcs)
        fun u hu ↦ (hz1 u hu).ne').div (continuousOn_const.sub
          (continuous_fst.comp_continuousOn hsol.continuousOn)).sqrt hrt) (fun u hu ↦
        let d := m6s_deriv hsol hu
        ((d.2.fun_div (d.2.const_sub 1) (hz1 u hu).ne').fun_div ((d.1.const_sub 1).sqrt
          (hx1 u hu).ne') (hrt u hu)).congr_deriv (by
            simp only [model6RegLeft_apply]; field_simp [(hx1 u hu).ne', (hz1 u hu).ne', hrt u hu,
              (by linarith : 1 - ξ ≠ 0)]; rw [pow_succ _ 2, Real.sq_sqrt (hx1 u hu).le]; ring)) ht
  have h1x0 := sub_pos.mpr (hp₀.1.2.trans (model6SingX_mem_Ioo hξ).2)
  have hC₀ : 0 < C₀ := div_pos (div_pos hp₀.2.1 (by linarith [hp₀.2.2])) (Real.sqrt_pos.mpr h1x0)
  have hnum : Tendsto (fun t ↦ C₀ * Real.sqrt (1 - (sol t).1)) atTop (𝓝 C₀) := by
    simpa [Function.comp_def] using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 1).comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx))
  have hz : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 z_inf) :=
    (hnum.div (tendsto_const_nhds.add hnum) (by linarith)).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hc := hIc t ht; rw [div_eq_iff (hrt t ht), div_eq_iff (hz1 t ht).ne'] at hc
      dsimp only [Pi.div_apply]; symm; rw [eq_div_iff (by positivity)]; linarith)
  have hCeq : C₀ * (1 - p₀.2) * Real.sqrt (1 - p₀.1) = p₀.2 := by
    dsimp [C₀]; field_simp [(Real.sqrt_pos.mpr h1x0).ne', (sub_pos.mpr hp₀.2.2).ne']
  have hle : p₀.2 ≤ C₀ * (1 - p₀.2) := by
    have hs := Real.sqrt_le_one.mpr (show 1 - p₀.1 ≤ 1 by linarith [hp₀.1.1])
    linarith [hCeq, mul_le_of_le_one_right (mul_pos hC₀ (sub_pos.mpr hp₀.2.2)).le hs]
  have hlt : 0 < p₀.1 → p₀.2 < C₀ * (1 - p₀.2) := fun hx0 ↦ by
    have hs := (Real.sqrt_lt' one_pos).mpr (show 1 - p₀.1 < 1 ^ 2 by norm_num; linarith)
    linarith [hCeq, mul_lt_of_lt_one_right (mul_pos hC₀ (sub_pos.mpr hp₀.2.2)) hs]
  refine ⟨hIc, ⟨div_pos hC₀ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    (le_div_iff₀ (by linarith)).mpr (by linarith), fun hx0 ↦ (lt_div_iff₀ (by linarith)).mpr
    (by linarith [hlt hx0]), model6P₅_apply z_inf ▸ hx.prodMk_nhds hz⟩
private lemma m6s_converge_P₆ {s w ξ : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hz1 : p₀.2 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (m6s_vec s w ξ) univ p₀ sol)
    (hsign : 0 < s * (p₀.1 - model6SingX ξ)) :
    (∀ t ≥ 0, (sol t).1 = p₀.1) ∧ Tendsto sol atTop (𝓝 (model6P₆ p₀.1)) := by
  have hx_c : ∀ t ≥ 0, (sol t).1 = p₀.1 := fun t ht ↦ (m6s_const0 (y := fun u ↦ (sol u).1)
    (continuous_fst.comp_continuousOn hsol.continuousOn) (fun u hu ↦ by
      have hd := (m6s_deriv hsol hu).1; simp only [h6] at hd; simpa [sub_self] using hd)
    ht).trans (congrArg Prod.fst hsol.apply_zero)
  have hz := tendsto_zero_of_logistic_le (c := -(m6s_g₂ s w ξ p₀)) (by
      rw [m6s_g₂_eq hξ h6]; exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith) hsign) (by norm_num))) (by simpa [hsol.apply_zero] using hz1)
    (fun _ ht ↦ (m6s_mem hp₀ hsol ht).2) (continuous_snd.comp_continuousOn hsol.continuousOn)
    (fun _ ht ↦ (m6s_deriv hsol ht).2) fun t ht ↦ by
      rw [m6s_snd]; dsimp [m6s_g₂]; rw [hx_c t ht]; exact le_of_eq (by ring)
  exact ⟨hx_c, model6P₆_apply p₀.1 ▸ (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_c t ht).symm)).prodMk_nhds
    hz⟩

theorem model6Left_converge_P₆ {w ξ : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico 0 (model6SingX ξ) ×ˢ Ico 0 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegLeft w ξ) univ p₀ sol) :
    (∀ t ≥ 0, (sol t).1 = p₀.1) ∧ Tendsto sol atTop (𝓝 (model6P₆ p₀.1)) :=
  m6s_converge_P₆ hξ h6 (model6LeftDomain_subset_unitSquare hξ
    ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1, hp₀.2.2.le⟩) hp₀.2.2 (m6s_eqL ▸ hsol) (by linarith [hp₀.1.2])
theorem model6Right_converge_P₆ {w ξ : ℝ} (hξ : ξ < 0) (h6 : ξ = 1 + w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ioc (model6SingX ξ) 1 ×ˢ Ico 0 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RegRight w ξ) univ p₀ sol) :
    (∀ t ≥ 0, (sol t).1 = p₀.1) ∧ Tendsto sol atTop (𝓝 (model6P₆ p₀.1)) :=
  m6s_converge_P₆ hξ h6 (model6RightDomain_subset_unitSquare hξ
    ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1, hp₀.2.2.le⟩) hp₀.2.2 (m6s_eqR ▸ hsol) (by linarith [hp₀.1.1])

/-! ### 6. Section 3.6 (`ξ < 0`) Prose Errata Verification -/
/-- Erratum verification (`Main_Rev.tex` lines 869, 884): prose swaps fluid dominance between
`P₁, P₃` (`Ω_f = 1`, second-fluid dominated) and `P₂, P₄` (`Ω_dm^eff = 1`). -/
theorem model6_neg_prose_dominance_erratum :
    (1 - model6P₁.1 = 1 ∧ model6P₁.1 = 0) ∧ (1 - model6P₃.1 = 1 ∧ model6P₃.1 = 0) ∧
    (1 - model6P₂.1 = 0 ∧ model6P₂.1 = 1) ∧ (1 - model6P₄.1 = 0 ∧ model6P₄.1 = 1) := by
  norm_num [model6P₁_def, model6P₂_def, model6P₃_def, model6P₄_def]
/-- Erratum verification (`Main_Rev.tex` line 882): prose writes `P₃(1, 1)` on
`ξ/(ξ - 1) < x ≤ 1`, whereas `P₃ = (0, 1) ∉ model6RightDomain ξ` and `(1, 1) = P₄`. -/
theorem model6_neg_prose_P3_typo_erratum {ξ : ℝ} (hξ : ξ < 0) :
    model6P₃ ≠ (1, 1) ∧ model6P₃ ∉ model6RightDomain ξ ∧ model6P₄ = (1, 1) ∧
      model6P₄ ∈ model6RightDomain ξ :=
  ⟨by norm_num [model6P₃_def], fun hm ↦ by rw [model6P₃_def] at hm; linarith
    [(model6SingX_mem_Ioo hξ).1, hm.1], model6P₄_def,
    model6P₄_def ▸ ⟨(model6SingX_mem_Ioo hξ).2, le_rfl, zero_le_one, le_rfl⟩⟩
/-- Erratum verification (`Main_Rev.tex` line 884): prose writes "`P₄` is unstable in `ξ < 1 + w`
where `P₂` is saddle" and adds "`w < -1`" to `P₂` stability; for `ξ < 0`, `P₄` is unstable and
`P₂` is saddle when `1 + w < ξ`, while `P₂` is LAS/saddle-free when `ξ < 1 + w` (all `w`). -/
theorem model6_neg_prose_P4_stability_erratum :
    (∀ w ξ : ℝ, ξ < 0 → ξ < 1 + w → ODE.IsLocallyAsymptoticallyStable (model6RegRight w ξ)
      model6P₂ ∧ 3 * (1 + w - ξ) / (ξ - 1) < 0 ∧ 0 < 3 * ξ / (2 * (ξ - 1)) ∧
      ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₄) ∧
    (∀ w ξ : ℝ, ξ < 0 → 1 + w < ξ → 0 < 3 * (1 + w - ξ) / (ξ - 1) ∧ 3 * ξ / (2 * (1 - ξ)) < 0 ∧
      ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₂ ∧
      0 < 3 * ξ / (2 * (ξ - 1)) ∧
      ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₄) ∧
    (let w₀ : ℝ := 1 / 10; let ξ₀ : ℝ := -(7 / 10); ξ₀ < 0 ∧ ξ₀ < 1 + w₀ ∧ ¬ w₀ < -1 ∧
      ODE.IsLocallyAsymptoticallyStable (model6RegRight w₀ ξ₀) model6P₂) :=
  ⟨fun _ _ hξ h1 ↦ ⟨model6Right_P₂_isLocallyAsymptoticallyStable hξ h1, div_neg_of_pos_of_neg
      (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith),
      model6Right_P₄_not_isLyapunovStableIn _ hξ⟩,
    fun _ _ hξ h1 ↦ ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_neg_of_neg_of_pos
      (by linarith) (by linarith), model6Right_P₂_not_isLyapunovStableIn hξ h1,
      div_pos_of_neg_of_neg (by linarith) (by linarith),
      model6Right_P₄_not_isLyapunovStableIn _ hξ⟩, ⟨by norm_num, by norm_num, by norm_num,
      model6Right_P₂_isLocallyAsymptoticallyStable (by norm_num) (by norm_num)⟩⟩

end Papers.arxiv_2502_03256
