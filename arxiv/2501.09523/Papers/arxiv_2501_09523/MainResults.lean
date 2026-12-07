module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean, "Rates
   of (T-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration",
   arXiv:2501.09523, https://arxiv.org/abs/2501.09523v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09523.LiminfModulus

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Uniform Rates of ($T$-)Asymptotic Regularity and Corollaries

Formalizes Section 4 (main theorem, monotone-factorized refinement, and corollaries) and
Subsection 6.2 (derivation of uniform rates from moduli of liminf) of Paulo Firmino and Laurențiu
Leuștean, *Rates of ($T$-)asymptotic regularity of the generalized Krasnoselskii-Mann-type
iteration* (`arXiv:2501.09523v2`):

- **Rate combinators (Section 4)**: `genKMRateT`, `genKMRate`, `inexactKMOmega`,
  `inexactKMOmegaSpecial`, `inexactKMOmegaHilbert`, `inexactKMRateT`, and `inexactKMRate`.
- **Main theorem and monotone-factorized refinement (Section 4 and Subsection 6.2)**:
  `rates_genKM` and `rates_genKM_special`.
- **Corollaries for Hilbert spaces, error-free, inexact, classical, and anchor iterations
  (Section 4)**: `rates_genKM_innerProductSpace`, `rates_genKM_errorFree`, `rates_inexactKM`,
  `rates_inexactKM_special`, `rates_inexactKM_innerProductSpace`, `rates_krasnoselskiiMann`,
  `rates_krasnoselskiiMann_special`, `rates_krasnoselskiiMann_innerProductSpace`,
  `isSeriesCauchyModulus_anchor`, `tsum_norm_anchor_le`, and `rates_genKM_anchor`.

## Main declarations

- `genKMRateT`, `genKMRate`, `inexactKMOmega`, `inexactKMOmegaSpecial`, `inexactKMOmegaHilbert`,
  `inexactKMRateT`, `inexactKMRate`
- `rates_genKM`, `rates_genKM_special`, `rates_genKM_innerProductSpace`, `rates_genKM_errorFree`
- `rates_inexactKM`, `rates_inexactKM_special`, `rates_inexactKM_innerProductSpace`
- `rates_krasnoselskiiMann`, `rates_krasnoselskiiMann_special`,
  `rates_krasnoselskiiMann_innerProductSpace`
- `isSeriesCauchyModulus_anchor`, `tsum_norm_anchor_le`, `rates_genKM_anchor`

## Source correspondence

- `main.tex` (`arXiv:2501.09523v2`, Section 4 and Subsection 6.2):
  - `\label{def-Phi-rate-T-as-reg}`: `genKMRateT`.
  - `\label{def-Psi-rate-as-reg}`: `genKMRate`.
  - `\label{main-thm-T-as-reg}`, `\label{def-bxz-bz-Mxnz}`: `rates_genKM`.
  - `\label{main-thm-T-as-reg-special-eta}`: `rates_genKM_special`.
  - `\label{cor-Hilbert-spaces}`: `rates_genKM_innerProductSpace`.
  - `\label{main-thm-T-as-reg-cor-rn0}`: `rates_genKM_errorFree`.
  - `\label{main-thm-T-as-reg-cor-inexact-KM}`, `\label{inexact-KM-Hilbert-defP}`:
    `inexactKMOmega`, `inexactKMOmegaSpecial`, `inexactKMOmegaHilbert`, `inexactKMRateT`,
    `inexactKMRate`, `rates_inexactKM`, `rates_inexactKM_special`,
    `rates_inexactKM_innerProductSpace`.
  - `\label{main-thm-T-as-reg-cor-Mann}`: `rates_krasnoselskiiMann`,
    `rates_krasnoselskiiMann_special`, `rates_krasnoselskiiMann_innerProductSpace`.
  - `\label{main-thm-T-as-reg-cor-1-alphan-betan-u}`: `isSeriesCauchyModulus_anchor`,
    `tsum_norm_anchor_le`, `rates_genKM_anchor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09523

open Finset Set

section RateCombinators

/-- The uniform rate of $T$-asymptotic regularity
$\Phi(k) = \sigma_2(\Omega(2k + 1) + \max(\sigma_1(8 M (k + 1) - 1), \sigma_3(8k + 7)) + 1)$. -/
def genKMRateT (σ₁ σ₂ σ₃ Ω : ℕ → ℕ) (M : ℕ) (k : ℕ) : ℕ :=
  σ₂ (Ω (2 * k + 1) + max (σ₁ (8 * M * (k + 1) - 1)) (σ₃ (8 * k + 7)) + 1)

/-- Definitional equality for `genKMRateT`. -/
theorem genKMRateT_def (σ₁ σ₂ σ₃ Ω : ℕ → ℕ) (M : ℕ) :
    genKMRateT σ₁ σ₂ σ₃ Ω M = fun k ↦
      σ₂ (Ω (2 * k + 1) + max (σ₁ (8 * M * (k + 1) - 1)) (σ₃ (8 * k + 7)) + 1) := by
  rfl

/-- Pointwise evaluation formula for `genKMRateT`. -/
@[simp, grind =]
theorem genKMRateT_apply (σ₁ σ₂ σ₃ Ω : ℕ → ℕ) (M k : ℕ) :
    genKMRateT σ₁ σ₂ σ₃ Ω M k =
      σ₂ (Ω (2 * k + 1) + max (σ₁ (8 * M * (k + 1) - 1)) (σ₃ (8 * k + 7)) + 1) := by
  rfl

/-- The uniform rate of asymptotic regularity $\Psi(k) = \Phi(2k + 1)$. -/
def genKMRate (σ₁ σ₂ σ₃ Ω : ℕ → ℕ) (M : ℕ) (k : ℕ) : ℕ :=
  genKMRateT σ₁ σ₂ σ₃ Ω M (2 * k + 1)

/-- Definitional equality for `genKMRate`. -/
theorem genKMRate_def (σ₁ σ₂ σ₃ Ω : ℕ → ℕ) (M : ℕ) :
    genKMRate σ₁ σ₂ σ₃ Ω M = fun k ↦ genKMRateT σ₁ σ₂ σ₃ Ω M (2 * k + 1) := by
  rfl

/-- Pointwise evaluation formula for `genKMRate`. -/
@[simp, grind =]
theorem genKMRate_apply (σ₁ σ₂ σ₃ Ω : ℕ → ℕ) (M k : ℕ) :
    genKMRate σ₁ σ₂ σ₃ Ω M k = genKMRateT σ₁ σ₂ σ₃ Ω M (2 * k + 1) := by
  rfl

/-- Auxiliary function
$\Omega^*(k) = \left\lceil \frac{(b + 2 M_r + 1)(k + 1)}{\eta(1 / ((b + M_r)(k + 1)))} \right\rceil$
for the inexact Krasnoselskii--Mann iteration ($\alpha_n = 1 - \beta_n$). -/
noncomputable def inexactKMOmega (η : ℝ → ℝ) (b M_r : ℕ) (k : ℕ) : ℕ :=
  Nat.ceil ((((b + 2 * M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
    η (1 / (((b + M_r : ℕ) : ℝ) * ((k : ℝ) + 1))))

/-- Definitional equality for `inexactKMOmega`. -/
theorem inexactKMOmega_def (η : ℝ → ℝ) (b M_r : ℕ) :
    inexactKMOmega η b M_r = fun k : ℕ ↦
      Nat.ceil ((((b + 2 * M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        η (1 / (((b + M_r : ℕ) : ℝ) * ((k : ℝ) + 1)))) := by
  rfl

/-- Pointwise evaluation formula for `inexactKMOmega`. -/
@[simp, grind =]
theorem inexactKMOmega_apply (η : ℝ → ℝ) (b M_r k : ℕ) :
    inexactKMOmega η b M_r k =
      Nat.ceil ((((b + 2 * M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        η (1 / (((b + M_r : ℕ) : ℝ) * ((k : ℝ) + 1)))) := by
  rfl

/-- Refined auxiliary function
$\Omega^*(k) = \left\lceil \frac{(b + 2 M_r + 1)(k + 1)}
{2 \tilde{\eta}(1 / ((b + M_r)(k + 1)))} \right\rceil$ for the inexact Krasnoselskii--Mann
iteration when $\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$. -/
noncomputable def inexactKMOmegaSpecial (η_tilde : ℝ → ℝ) (b M_r : ℕ) (k : ℕ) : ℕ :=
  Nat.ceil ((((b + 2 * M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
    (2 * η_tilde (1 / (((b + M_r : ℕ) : ℝ) * ((k : ℝ) + 1)))))

/-- Definitional equality for `inexactKMOmegaSpecial`. -/
theorem inexactKMOmegaSpecial_def (η_tilde : ℝ → ℝ) (b M_r : ℕ) :
    inexactKMOmegaSpecial η_tilde b M_r = fun k : ℕ ↦
      Nat.ceil ((((b + 2 * M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        (2 * η_tilde (1 / (((b + M_r : ℕ) : ℝ) * ((k : ℝ) + 1))))) := by
  rfl

/-- Pointwise evaluation formula for `inexactKMOmegaSpecial`. -/
@[simp, grind =]
theorem inexactKMOmegaSpecial_apply (η_tilde : ℝ → ℝ) (b M_r k : ℕ) :
    inexactKMOmegaSpecial η_tilde b M_r k =
      Nat.ceil ((((b + 2 * M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        (2 * η_tilde (1 / (((b + M_r : ℕ) : ℝ) * ((k : ℝ) + 1))))) := by
  rfl

/-- Quadratic Hilbert-space auxiliary function
$\Omega^*(k) = 4 (b + M_r)(b + 2 M_r + 1)(k + 1)^2$ for the inexact Krasnoselskii--Mann
iteration. -/
def inexactKMOmegaHilbert (b M_r : ℕ) (k : ℕ) : ℕ :=
  4 * (b + M_r) * (b + 2 * M_r + 1) * (k + 1) ^ 2

/-- Definitional equality for `inexactKMOmegaHilbert`. -/
theorem inexactKMOmegaHilbert_def (b M_r : ℕ) :
    inexactKMOmegaHilbert b M_r = fun k ↦ 4 * (b + M_r) * (b + 2 * M_r + 1) * (k + 1) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `inexactKMOmegaHilbert`. -/
@[simp, grind =]
theorem inexactKMOmegaHilbert_apply (b M_r k : ℕ) :
    inexactKMOmegaHilbert b M_r k = 4 * (b + M_r) * (b + 2 * M_r + 1) * (k + 1) ^ 2 := by
  rfl

/-- Rate of $T$-asymptotic regularity
$\Phi^*(k) = \sigma_2(\Omega^*(2k + 1) + \sigma_3(8k + 7) + 1)$ for the inexact
Krasnoselskii--Mann iteration. -/
def inexactKMRateT (σ₂ σ₃ Ω_star : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₂ (Ω_star (2 * k + 1) + σ₃ (8 * k + 7) + 1)

/-- Definitional equality for `inexactKMRateT`. -/
theorem inexactKMRateT_def (σ₂ σ₃ Ω_star : ℕ → ℕ) :
    inexactKMRateT σ₂ σ₃ Ω_star = fun k ↦ σ₂ (Ω_star (2 * k + 1) + σ₃ (8 * k + 7) + 1) := by
  rfl

/-- Pointwise evaluation formula for `inexactKMRateT`. -/
@[simp, grind =]
theorem inexactKMRateT_apply (σ₂ σ₃ Ω_star : ℕ → ℕ) (k : ℕ) :
    inexactKMRateT σ₂ σ₃ Ω_star k = σ₂ (Ω_star (2 * k + 1) + σ₃ (8 * k + 7) + 1) := by
  rfl

/-- Rate of asymptotic regularity $\Psi^*(k) = \Phi^*(2k + 1)$ for the inexact
Krasnoselskii--Mann iteration. -/
def inexactKMRate (σ₂ σ₃ Ω_star : ℕ → ℕ) (k : ℕ) : ℕ :=
  inexactKMRateT σ₂ σ₃ Ω_star (2 * k + 1)

/-- Definitional equality for `inexactKMRate`. -/
theorem inexactKMRate_def (σ₂ σ₃ Ω_star : ℕ → ℕ) :
    inexactKMRate σ₂ σ₃ Ω_star = fun k ↦ inexactKMRateT σ₂ σ₃ Ω_star (2 * k + 1) := by
  rfl

/-- Pointwise evaluation formula for `inexactKMRate`. -/
@[simp, grind =]
theorem inexactKMRate_apply (σ₂ σ₃ Ω_star : ℕ → ℕ) (k : ℕ) :
    inexactKMRate σ₂ σ₃ Ω_star k = inexactKMRateT σ₂ σ₃ Ω_star (2 * k + 1) := by
  rfl

private lemma inexactKMOmega_eq_genKMOmega (η : ℝ → ℝ) (b M_r : ℕ) :
    inexactKMOmega η b M_r = genKMOmega η b 0 M_r (b + M_r) := by
  ext k
  rw [inexactKMOmega_apply, genKMOmega_apply]
  have h1 : b + 2 * M_r + 1 = (b + M_r) + 0 * b + M_r + 1 := by omega
  rw [h1]

private lemma inexactKMOmegaSpecial_eq_genKMOmegaSpecial (η_tilde : ℝ → ℝ) (b M_r : ℕ) :
    inexactKMOmegaSpecial η_tilde b M_r = genKMOmegaSpecial η_tilde b 0 M_r (b + M_r) := by
  ext k
  rw [inexactKMOmegaSpecial_apply, genKMOmegaSpecial_apply]
  have h1 : b + 2 * M_r + 1 = (b + M_r) + 0 * b + M_r + 1 := by omega
  rw [h1]

private lemma inexactKMOmegaHilbert_eq_genKMOmegaHilbert (b M_r : ℕ) :
    inexactKMOmegaHilbert b M_r = genKMOmegaHilbert b 0 M_r (b + M_r) := by
  ext k
  rw [inexactKMOmegaHilbert_apply, genKMOmegaHilbert_apply]
  ring

private lemma inexactKMRateT_eq_genKMRateT (σ₂ σ₃ Ω_star : ℕ → ℕ) (M : ℕ) :
    inexactKMRateT σ₂ σ₃ Ω_star = genKMRateT (fun _ ↦ 0) σ₂ σ₃ Ω_star M := by
  ext k
  simp [inexactKMRateT_apply, genKMRateT_apply]

private lemma inexactKMRate_eq_genKMRate (σ₂ σ₃ Ω_star : ℕ → ℕ) (M : ℕ) :
    inexactKMRate σ₂ σ₃ Ω_star = genKMRate (fun _ ↦ 0) σ₂ σ₃ Ω_star M := by
  ext k
  rw [inexactKMRate_apply, genKMRate_apply, inexactKMRateT_eq_genKMRateT (M := M)]

end RateCombinators

section MainResultsAndCorollaries

private lemma rates_of_isLiminfModulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ Ω : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (hM : M = M₀ + b)
    (hlim : IsLiminfModulus (fun n ↦ ‖genKM T α β r x n - T (genKM T α β r x n)‖)
      (genKMLiminfModulus σ₂ Ω)) :
    IsRateOfTAsymptoticRegularity T (genKM T α β r x) (genKMRateT σ₁ σ₂ σ₃ Ω M) ∧
      IsRateOfAsymptoticRegularity (genKM T α β r x) (genKMRate σ₁ σ₂ σ₃ Ω M) := by
  have hM_pos : 1 ≤ M := by omega
  have hxn_le : ∀ n, ‖genKM T α β r x n‖ ≤ (M : ℝ) :=
    norm_genKM_le_M hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ hM
  have hψ : IsSeriesCauchyModulus
      (fun n ↦ ((2 * M : ℕ) : ℝ) * (1 - α n - β n) + ((2 : ℕ) : ℝ) * ‖r n‖)
      (fun k ↦ max (σ₁ (2 * (2 * M) * (k + 1) - 1)) (σ₃ (2 * 2 * (k + 1) - 1))) :=
    isSeriesCauchyModulus_linearComb_nat (by omega : 1 ≤ 2 * M) (by omega : 1 ≤ 2) hC1 hC3
  have hstep : ∀ n, ‖genKM T α β r x (n + 1) - T (genKM T α β r x (n + 1))‖ ≤
      ‖genKM T α β r x n - T (genKM T α β r x n)‖ +
        (((2 * M : ℕ) : ℝ) * (1 - α n - β n) + ((2 : ℕ) : ℝ) * ‖r n‖) := by
    intro n
    have h1 := norm_genKM_succ_sub_map_le hT hβ hαβ r x n
    have h2 : 2 * (1 - α n - β n) * ‖genKM T α β r x n‖ ≤ ((2 * M : ℕ) : ℝ) * (1 - α n - β n) := by
      have hnn : 0 ≤ 2 * (1 - α n - β n) := by linarith [hαβ n]
      have hm := mul_le_mul_of_nonneg_left (hxn_le n) hnn
      push_cast
      linarith
    push_cast at h2 ⊢
    linarith
  have hb_nn : ∀ n, 0 ≤ ((2 * M : ℕ) : ℝ) * (1 - α n - β n) + ((2 : ℕ) : ℝ) * ‖r n‖ := by
    intro n
    have h1 : 0 ≤ 1 - α n - β n := by linarith [hαβ n]
    have h2 : 0 ≤ ‖r n‖ := norm_nonneg (r n)
    positivity
  have hrateT_raw := isRateOfConvergence_zero_of_isLiminfModulus
    (fun _ ↦ norm_nonneg _) hb_nn hlim hψ hstep
  have hrateT_eq : (fun k ↦ genKMLiminfModulus σ₂ Ω (2 * k + 1)
      (max (σ₁ (2 * (2 * M) * (2 * k + 1 + 1) - 1)) (σ₃ (2 * 2 * (2 * k + 1 + 1) - 1)) + 1)) =
      genKMRateT σ₁ σ₂ σ₃ Ω M := by
    ext k
    rw [genKMLiminfModulus_apply, genKMRateT_apply]
    have h1 : 2 * (2 * M) * (2 * k + 1 + 1) - 1 = 8 * M * (k + 1) - 1 := by
      have hm : 2 * (2 * M) * (2 * k + 1 + 1) = 8 * M * (k + 1) := by ring
      rw [hm]
    have h2 : 2 * 2 * (2 * k + 1 + 1) - 1 = 8 * k + 7 := by omega
    rw [h1, h2]
    congr 1
  rw [hrateT_eq] at hrateT_raw
  have hrateT : IsRateOfTAsymptoticRegularity T (genKM T α β r x) (genKMRateT σ₁ σ₂ σ₃ Ω M) :=
    hrateT_raw
  refine ⟨hrateT, ?_⟩
  rw [isRateOfAsymptoticRegularity_iff_norm_succ_sub]
  intro k n hn
  rw [genKMRate_apply] at hn
  have hT_bound : ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤ 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) :=
    isRateOfTAsymptoticRegularity_iff.mp hrateT (2 * k + 1) n hn
  have hmem_Ico : ∀ i, α i * β i / (α i + β i) ∈ Set.Ico (0 : ℝ) 1 :=
    fun i ↦ mul_div_add_mem_Ico (hα i) (hβ i) (hαβ i) (hC2_pos i)
  have hσ₂_ge := le_of_isRateOfDivergence_of_mem_Ico hmem_Ico hC2_div
    (Ω (2 * (2 * k + 1) + 1) +
      max (σ₁ (8 * M * (2 * k + 1 + 1) - 1)) (σ₃ (8 * (2 * k + 1) + 7)) + 1)
  rw [genKMRateT_apply] at hn
  have hmax_le : max (σ₁ (16 * M * (k + 1) - 1)) (σ₃ (16 * k + 15)) + 1 ≤ n := by
    have ha : 8 * M * (2 * k + 1 + 1) = 16 * M * (k + 1) := by ring
    have hb1 : 8 * (2 * k + 1) + 7 = 16 * k + 15 := by omega
    rw [ha, hb1] at hσ₂_ge hn
    omega
  have hn_σ₁ : σ₁ (16 * M * (k + 1) - 1) + 1 ≤ n :=
    (Nat.add_le_add_right (le_max_left _ _) 1).trans hmax_le
  have hn_σ₃ : σ₃ (16 * k + 15) + 1 ≤ n :=
    (Nat.add_le_add_right (le_max_right _ _) 1).trans hmax_le
  have hr_conv := isRateOfConvergence_zero_of_isSeriesCauchyModulus
    (fun i ↦ norm_nonneg (r i)) hC3 (16 * k + 15) n hn_σ₃
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (r n))] at hr_conv
  have hab_conv := isRateOfConvergence_zero_of_isSeriesCauchyModulus
    (fun i ↦ by linarith [hαβ i]) hC1 (16 * M * (k + 1) - 1) n hn_σ₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hαβ n])] at hab_conv
  have hab_M : (1 - α n - β n) * (M : ℝ) ≤ 1 / (16 * ((k : ℝ) + 1)) := by
    have hpos16 : 1 ≤ 16 * M * (k + 1) := by nlinarith
    have hden : (((16 * M * (k + 1) - 1 : ℕ) : ℝ) + 1) = 16 * (M : ℝ) * ((k : ℝ) + 1) := by
      have hnat : (16 * M * (k + 1) - 1) + 1 = 16 * M * (k + 1) := by omega
      exact_mod_cast hnat
    rw [hden] at hab_conv
    have hmul := mul_le_mul_of_nonneg_right hab_conv (Nat.cast_nonneg M)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hrhs : (1 / (16 * (M : ℝ) * ((k : ℝ) + 1))) * (M : ℝ) = 1 / (16 * ((k : ℝ) + 1)) := by
      field_simp [hM_ne, hk_ne]
    linarith
  have hr_bound : ‖r n‖ ≤ 1 / (16 * ((k : ℝ) + 1)) := by
    have hden : (((16 * k + 15 : ℕ) : ℝ) + 1) = 16 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hden] at hr_conv
  have hT_half : ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have hden : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hden] at hT_bound
  have hdisp := norm_genKM_succ_sub_self_le T (fun i ↦ (hβ i).1) hαβ r x n
  have hβ_le : β n * ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤
      ‖genKM T α β r x n - T (genKM T α β r x n)‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (hβ n).2
  have hx_mul : (1 - α n - β n) * ‖genKM T α β r x n‖ ≤ (1 - α n - β n) * (M : ℝ) :=
    mul_le_mul_of_nonneg_left (hxn_le n) (by linarith [hαβ n])
  have hsum_frac : 1 / (2 * ((k : ℝ) + 1)) + 1 / (16 * ((k : ℝ) + 1)) +
      1 / (16 * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : 1 / (2 * ((k : ℝ) + 1)) + 1 / (16 * ((k : ℝ) + 1)) +
        1 / (16 * ((k : ℝ) + 1)) = (5 / 8 : ℝ) * (1 / ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne']
      ring
    rw [hrew]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  linarith

/-- Uniform rates $\Phi$ of $T$-asymptotic regularity and $\Psi$ of asymptotic regularity for the
generalized Krasnoselskii--Mann-type iteration in a uniformly convex normed space with modulus of
uniform convexity $\eta$. -/
theorem rates_genKM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (hM : M = M₀ + b) :
    IsRateOfTAsymptoticRegularity T (genKM T α β r x)
        (genKMRateT σ₁ σ₂ σ₃ (genKMOmega η b M_αβ M_r M₀) M) ∧
      IsRateOfAsymptoticRegularity (genKM T α β r x)
        (genKMRate σ₁ σ₂ σ₃ (genKMOmega η b M_αβ M_r M₀) M) :=
  rates_of_isLiminfModulus hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb hM₀ hM
    (isLiminfModulus_genKM hη hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb hM₀)

/-- Refined uniform rates $\tilde{\Phi}$ and $\tilde{\Psi}$ when the modulus of uniform convexity
factors as $\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$
monotone on $(0, 2]$. -/
theorem rates_genKM_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η η_tilde : ℝ → ℝ} (hη : IsUniformConvexModulus X η)
    (hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, η ε = ε * η_tilde ε)
    (hmono : MonotoneOn η_tilde (Set.Ioc (0 : ℝ) 2))
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (hM : M = M₀ + b) :
    IsRateOfTAsymptoticRegularity T (genKM T α β r x)
        (genKMRateT σ₁ σ₂ σ₃ (genKMOmegaSpecial η_tilde b M_αβ M_r M₀) M) ∧
      IsRateOfAsymptoticRegularity (genKM T α β r x)
        (genKMRate σ₁ σ₂ σ₃ (genKMOmegaSpecial η_tilde b M_αβ M_r M₀) M) :=
  rates_of_isLiminfModulus hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb hM₀ hM
    (isLiminfModulus_genKM_special hη hdecomp hmono hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3
      hM_αβ hM_r hb_pos hb hM₀)

/-- Uniform rates in a real inner product space (including all real Hilbert spaces), using the
polynomial auxiliary function
$\tilde{\Omega}(k) = 4 M_0 (M_0 + M_{\alpha,\beta} b + M_r + 1)(k + 1)^2$. -/
theorem rates_genKM_innerProductSpace {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (hM : M = M₀ + b) :
    IsRateOfTAsymptoticRegularity T (genKM T α β r x)
        (genKMRateT σ₁ σ₂ σ₃ (genKMOmegaHilbert b M_αβ M_r M₀) M) ∧
      IsRateOfAsymptoticRegularity (genKM T α β r x)
        (genKMRate σ₁ σ₂ σ₃ (genKMOmegaHilbert b M_αβ M_r M₀) M) := by
  have hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, hilbertModulus ε = ε * (ε / 8) := by
    intro ε _
    rw [hilbertModulus_apply]
    ring
  have hmono : MonotoneOn (fun ε : ℝ ↦ ε / 8) (Set.Ioc (0 : ℝ) 2) :=
    fun _ _ _ _ hab ↦ by linarith
  have hspec := rates_genKM_special isUniformConvexModulus_innerProductSpace hdecomp hmono hT
    hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb hM₀ hM
  have hΩ_eq : genKMOmegaSpecial (fun ε ↦ ε / 8) b M_αβ M_r M₀ =
      genKMOmegaHilbert b M_αβ M_r M₀ := by
    ext k
    exact genKMOmegaSpecial_hilbert b M_αβ M_r (by omega : 1 ≤ M₀) k
  rwa [hΩ_eq] at hspec

private lemma zero_error_series_bounds {X : Type*} [NormedAddCommGroup X]
    {r : ℕ → X} (hr : ∀ n, r n = 0) :
    IsSeriesCauchyModulus (fun n ↦ ‖r n‖) (fun _ ↦ 0) ∧
      ∑' n : ℕ, ‖r n‖ ≤ ((0 : ℕ) : ℝ) := by
  have hnorm_zero : (fun n ↦ ‖r n‖) = fun _ ↦ (0 : ℝ) := by
    ext n
    rw [hr n, norm_zero]
  rw [hnorm_zero]
  exact ⟨isSeriesCauchyModulus_zero, tsum_zero_le_zero⟩

private lemma inexactKM_param_hyps {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    {σ₂ : ℕ → ℕ} (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂) :
    (∀ n, 1 - β n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, (1 - β n) + β n ≤ 1) ∧
      IsSeriesCauchyModulus (fun n ↦ 1 - (1 - β n) - β n) (fun _ ↦ 0) ∧
      ∑' n : ℕ, (1 - (1 - β n) - β n) ≤ ((0 : ℕ) : ℝ) ∧
      (∀ n, 0 < (1 - β n) + β n) ∧
      IsRateOfDivergence (fun n ↦ (1 - β n) * β n / ((1 - β n) + β n)) σ₂ := by
  have hsub_zero : (fun n ↦ 1 - (1 - β n) - β n) = fun _ ↦ (0 : ℝ) := by ext n; ring
  have hdiv_eq : (fun n ↦ (1 - β n) * β n / ((1 - β n) + β n)) = fun n ↦ β n * (1 - β n) := by
    ext n; ring
  refine ⟨fun n ↦ ⟨sub_nonneg.mpr (hβ n).2, by linarith [(hβ n).1]⟩,
    fun _ ↦ by linarith, ?_, ?_, fun _ ↦ by linarith, ?_⟩
  · rw [hsub_zero]; exact isSeriesCauchyModulus_zero
  · rw [hsub_zero]; exact tsum_zero_le_zero
  · rwa [hdiv_eq]

/-- Specialization of the main rate theorem to the error-free iteration ($r_n = 0$ for all
$n \in \mathbb{N}$), taking $\sigma_3(k) = 0$, $M_r = 0$, and $M_0 = b + M_{\alpha,\beta} b$. -/
theorem rates_genKM_errorFree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} (hr : ∀ n, r n = 0)
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₁ σ₂ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    {M_αβ b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b) (hM : M = M₀ + b) :
    IsRateOfTAsymptoticRegularity T (genKM T α β r x)
        (genKMRateT σ₁ σ₂ (fun _ ↦ 0) (genKMOmega η b M_αβ 0 M₀) M) ∧
      IsRateOfAsymptoticRegularity (genKM T α β r x)
        (genKMRate σ₁ σ₂ (fun _ ↦ 0) (genKMOmega η b M_αβ 0 M₀) M) := by
  obtain ⟨hC3, hM_r⟩ := zero_error_series_bounds hr
  exact rates_genKM hη hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb
    (by omega : M₀ = b + M_αβ * b + 0) hM

/-- Uniform rates $\Phi^*$ and $\Psi^*$ for the inexact Krasnoselskii--Mann iteration
$x_{n+1} = (1 - \beta_n) x_n + \beta_n T(x_n) + r_n$ in a uniformly convex normed space with
modulus $\eta$. -/
theorem rates_inexactKM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {r : ℕ → X}
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₂ σ₃ : ℕ → ℕ}
    (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_r b : ℕ} (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRateT σ₂ σ₃ (inexactKMOmega η b M_r)) ∧
      IsRateOfAsymptoticRegularity (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRate σ₂ σ₃ (inexactKMOmega η b M_r)) := by
  obtain ⟨hα, hαβ, hC1, hM_αβ, hC2_pos, hC2_div⟩ := inexactKM_param_hyps hβ hC2_star
  have hmain := rates_genKM hη hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb
    (M₀ := b + M_r) (M := 2 * b + M_r) (by omega) (by omega)
  rwa [← inexactKMOmega_eq_genKMOmega, ← inexactKMRateT_eq_genKMRateT,
    ← inexactKMRate_eq_genKMRate] at hmain

/-- Refined uniform rates $\Phi^*$ and $\Psi^*$ for the inexact Krasnoselskii--Mann iteration when
$\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone on
$(0, 2]$. -/
theorem rates_inexactKM_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η η_tilde : ℝ → ℝ} (hη : IsUniformConvexModulus X η)
    (hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, η ε = ε * η_tilde ε)
    (hmono : MonotoneOn η_tilde (Set.Ioc (0 : ℝ) 2))
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {r : ℕ → X}
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₂ σ₃ : ℕ → ℕ}
    (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_r b : ℕ} (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRateT σ₂ σ₃ (inexactKMOmegaSpecial η_tilde b M_r)) ∧
      IsRateOfAsymptoticRegularity (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRate σ₂ σ₃ (inexactKMOmegaSpecial η_tilde b M_r)) := by
  obtain ⟨hα, hαβ, hC1, hM_αβ, hC2_pos, hC2_div⟩ := inexactKM_param_hyps hβ hC2_star
  have hmain := rates_genKM_special hη hdecomp hmono hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3
    hM_αβ hM_r hb_pos hb (M₀ := b + M_r) (M := 2 * b + M_r) (by omega) (by omega)
  rwa [← inexactKMOmegaSpecial_eq_genKMOmegaSpecial, ← inexactKMRateT_eq_genKMRateT,
    ← inexactKMRate_eq_genKMRate] at hmain

/-- Uniform rates $\Phi^*$ and $\Psi^*$ for the inexact Krasnoselskii--Mann iteration in a real
inner product space, with $\Omega^*(k) = 4 (b + M_r)(b + 2 M_r + 1)(k + 1)^2$. -/
theorem rates_inexactKM_innerProductSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {r : ℕ → X}
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₂ σ₃ : ℕ → ℕ}
    (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_r b : ℕ} (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRateT σ₂ σ₃ (inexactKMOmegaHilbert b M_r)) ∧
      IsRateOfAsymptoticRegularity (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRate σ₂ σ₃ (inexactKMOmegaHilbert b M_r)) := by
  obtain ⟨hα, hαβ, hC1, hM_αβ, hC2_pos, hC2_div⟩ := inexactKM_param_hyps hβ hC2_star
  have hmain := rates_genKM_innerProductSpace hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r
    hb_pos hb (M₀ := b + M_r) (M := 2 * b + M_r) (by omega) (by omega)
  rwa [← inexactKMOmegaHilbert_eq_genKMOmegaHilbert, ← inexactKMRateT_eq_genKMRateT,
    ← inexactKMRate_eq_genKMRate] at hmain

/-- Uniform rates for the classical Krasnoselskii--Mann iteration
$x_{n+1} = (1 - \beta_n) x_n + \beta_n T(x_n)$ ($r_n = 0$, $\sigma_3(k) = 0$, $M_r = 0$) in a
uniformly convex normed space with modulus $\eta$. -/
theorem rates_krasnoselskiiMann {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {r : ℕ → X} (hr : ∀ n, r n = 0)
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₂ : ℕ → ℕ}
    (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRateT σ₂ (fun _ ↦ 0) (inexactKMOmega η b 0)) ∧
      IsRateOfAsymptoticRegularity (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRate σ₂ (fun _ ↦ 0) (inexactKMOmega η b 0)) := by
  obtain ⟨hC3, hM_r⟩ := zero_error_series_bounds hr
  exact rates_inexactKM hη hT hβ hz hC2_star hC3 hM_r hb_pos hb

/-- Refined uniform rates for the classical Krasnoselskii--Mann iteration when
$\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone on
$(0, 2]$. -/
theorem rates_krasnoselskiiMann_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η η_tilde : ℝ → ℝ} (hη : IsUniformConvexModulus X η)
    (hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, η ε = ε * η_tilde ε)
    (hmono : MonotoneOn η_tilde (Set.Ioc (0 : ℝ) 2))
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {r : ℕ → X} (hr : ∀ n, r n = 0)
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₂ : ℕ → ℕ}
    (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRateT σ₂ (fun _ ↦ 0) (inexactKMOmegaSpecial η_tilde b 0)) ∧
      IsRateOfAsymptoticRegularity (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRate σ₂ (fun _ ↦ 0) (inexactKMOmegaSpecial η_tilde b 0)) := by
  obtain ⟨hC3, hM_r⟩ := zero_error_series_bounds hr
  exact rates_inexactKM_special hη hdecomp hmono hT hβ hz hC2_star hC3 hM_r hb_pos hb

/-- Uniform rates for the classical Krasnoselskii--Mann iteration in a real inner product space,
with $\Omega^*(k) = 4 b (b + 1)(k + 1)^2$. -/
theorem rates_krasnoselskiiMann_innerProductSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {r : ℕ → X} (hr : ∀ n, r n = 0)
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₂ : ℕ → ℕ}
    (hC2_star : IsRateOfDivergence (fun n ↦ β n * (1 - β n)) σ₂)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRateT σ₂ (fun _ ↦ 0) (inexactKMOmegaHilbert b 0)) ∧
      IsRateOfAsymptoticRegularity (genKM T (fun n ↦ 1 - β n) β r x)
        (inexactKMRate σ₂ (fun _ ↦ 0) (inexactKMOmegaHilbert b 0)) := by
  obtain ⟨hC3, hM_r⟩ := zero_error_series_bounds hr
  exact rates_inexactKM_innerProductSpace hT hβ hz hC2_star hC3 hM_r hb_pos hb

/-- Series Cauchy modulus $k \mapsto \sigma_1(\lceil \|u\| \rceil (k + 1) - 1)$ for the
anchor-error sequence $r_n = (1 - \alpha_n - \beta_n) u$ with $u \ne 0$. -/
theorem isSeriesCauchyModulus_anchor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α β : ℕ → ℝ} (hαβ : ∀ n, α n + β n ≤ 1) {σ₁ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    {u : X} (hu : u ≠ 0) :
    IsSeriesCauchyModulus (fun n ↦ ‖(1 - α n - β n) • u‖)
      (fun k ↦ σ₁ (Nat.ceil ‖u‖ * (k + 1) - 1)) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hceil_pos : 1 ≤ Nat.ceil ‖u‖ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
  have hqk_pos : 1 ≤ Nat.ceil ‖u‖ * (k + 1) := Nat.mul_pos hceil_pos (Nat.succ_pos k)
  have hsub_nn : ∀ i, 0 ≤ 1 - α i - β i := fun i ↦ by linarith [hαβ i]
  have hsplit : ∑ i ∈ Finset.range (n + p + 1), ‖(1 - α i - β i) • u‖ -
      ∑ i ∈ Finset.range (n + 1), ‖(1 - α i - β i) • u‖ =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖(1 - α i - β i) • u‖ := by
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ ‖(1 - α i - β i) • u‖)
      (by omega : n + 1 ≤ n + p + 1), add_sub_cancel_left]
    congr 1
  rw [hsplit, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
  have hsum_eq : ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖(1 - α i - β i) • u‖ =
      (∑ i ∈ Finset.Icc (n + 1) (n + p), (1 - α i - β i)) * ‖u‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hsub_nn i)]
  rw [hsum_eq]
  have htail := sum_Icc_le_of_isSeriesCauchyModulus hsub_nn hC1
    (k := Nat.ceil ‖u‖ * (k + 1) - 1) hn p
  have hden : (((Nat.ceil ‖u‖ * (k + 1) - 1 : ℕ) : ℝ) + 1) =
      (Nat.ceil ‖u‖ : ℝ) * ((k : ℝ) + 1) := by
    have hnat : (Nat.ceil ‖u‖ * (k + 1) - 1) + 1 = Nat.ceil ‖u‖ * (k + 1) := by omega
    exact_mod_cast hnat
  rw [hden] at htail
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc (n + 1) (n + p), (1 - α i - β i) :=
    Finset.sum_nonneg fun i _ ↦ hsub_nn i
  have hceil_ne : (Nat.ceil ‖u‖ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  calc (∑ i ∈ Finset.Icc (n + 1) (n + p), (1 - α i - β i)) * ‖u‖
      ≤ (∑ i ∈ Finset.Icc (n + 1) (n + p), (1 - α i - β i)) * (Nat.ceil ‖u‖ : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil ‖u‖) hsum_nn
    _ ≤ (1 / ((Nat.ceil ‖u‖ : ℝ) * ((k : ℝ) + 1))) * (Nat.ceil ‖u‖ : ℝ) :=
        mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)
    _ = 1 / ((k : ℝ) + 1) := by field_simp [hceil_ne, hk_ne]

/-- Infinite-sum bound $\sum_{n=0}^\infty \|(1 - \alpha_n - \beta_n) u\| \le
M_{\alpha,\beta} \lceil \|u\| \rceil$ under `(C1)`. -/
theorem tsum_norm_anchor_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α β : ℕ → ℝ} (hαβ : ∀ n, α n + β n ≤ 1) {σ₁ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    {M_αβ : ℕ} (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ)) (u : X) :
    ∑' n : ℕ, ‖(1 - α n - β n) • u‖ ≤ ((M_αβ * Nat.ceil ‖u‖ : ℕ) : ℝ) := by
  have hsub_nn : ∀ n, 0 ≤ 1 - α n - β n := fun n ↦ by linarith [hαβ n]
  have hsum : Summable (fun n ↦ 1 - α n - β n) := summable_of_isSeriesCauchyModulus hsub_nn hC1
  have hrew : (fun n ↦ ‖(1 - α n - β n) • u‖) = fun n ↦ (1 - α n - β n) * ‖u‖ := by
    ext n
    rw [norm_smul, Real.norm_of_nonneg (hsub_nn n)]
  rw [hrew, hsum.tsum_mul_right]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (1 - α n - β n) := tsum_nonneg hsub_nn
  calc (∑' n : ℕ, (1 - α n - β n)) * ‖u‖
      ≤ (M_αβ : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_right hM_αβ (norm_nonneg u)
    _ ≤ (M_αβ : ℝ) * (Nat.ceil ‖u‖ : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil ‖u‖) (Nat.cast_nonneg M_αβ)
    _ = ((M_αβ * Nat.ceil ‖u‖ : ℕ) : ℝ) := by push_cast; ring

/-- Uniform rates for the anchor-perturbed iteration
$x_{n+1} = \alpha_n x_n + \beta_n T(x_n) + (1 - \alpha_n - \beta_n) u$ ($u \ne 0$), with
$M_r = M_{\alpha,\beta} \lceil \|u\| \rceil$ and
$\sigma_3(k) = \sigma_1(\lceil \|u\| \rceil (k + 1) - 1)$. -/
theorem rates_genKM_anchor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {u : X} (hu : u ≠ 0)
    {x z : X} (hz : z ∈ Function.fixedPoints T) {σ₁ σ₂ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    {M_αβ b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_αβ * Nat.ceil ‖u‖) (hM : M = M₀ + b) :
    IsRateOfTAsymptoticRegularity T (genKM T α β (fun n ↦ (1 - α n - β n) • u) x)
        (genKMRateT σ₁ σ₂ (fun k ↦ σ₁ (Nat.ceil ‖u‖ * (k + 1) - 1))
          (genKMOmega η b M_αβ (M_αβ * Nat.ceil ‖u‖) M₀) M) ∧
      IsRateOfAsymptoticRegularity (genKM T α β (fun n ↦ (1 - α n - β n) • u) x)
        (genKMRate σ₁ σ₂ (fun k ↦ σ₁ (Nat.ceil ‖u‖ * (k + 1) - 1))
          (genKMOmega η b M_αβ (M_αβ * Nat.ceil ‖u‖) M₀) M) :=
  rates_genKM hη hT hα hβ hαβ hz hC1 hC2_pos hC2_div
    (isSeriesCauchyModulus_anchor hαβ hC1 hu) hM_αβ
    (tsum_norm_anchor_le hαβ hC1 hM_αβ u) hb_pos hb hM₀ hM

end MainResultsAndCorollaries

end Papers.arxiv_2501_09523
