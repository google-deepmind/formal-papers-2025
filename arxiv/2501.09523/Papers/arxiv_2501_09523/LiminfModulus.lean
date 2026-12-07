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

public import Papers.arxiv_2501_09523.Iterates
public import Papers.arxiv_2501_09523.QuantitativeLemmas

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Uniform Iterate Bounds and Moduli of Liminf

Formalizes the iterate upper bounds from Subsection 3.2 and Section 6 together with the moduli of
liminf from Subsection 6.1 of Paulo Firmino and Laurențiu Leuștean, *Rates of ($T$-)asymptotic
regularity of the generalized Krasnoselskii-Mann-type iteration* (`arXiv:2501.09523v2`):

- **Uniform iterate bounds (Subsection 3.2 and Section 6)**: `norm_genKM_sub_le_of_series_bounds`,
  `norm_genKM_sub_le_M0`, `norm_genKM_le_M`, and `norm_genKM_sub_le_and_norm_le`.
- **Auxiliary modulus combinators (Sections 4 and 6.1)**: `genKMOmega`, `genKMOmegaSpecial`,
  `genKMOmegaHilbert`, `genKMOmegaSpecial_hilbert`, and `genKMLiminfModulus`.
- **Moduli of liminf for the fixed-point residual (Subsection 6.1)**: `mul_div_add_mem_Ico`,
  `isLiminfModulus_genKM`, `liminf_norm_genKM_sub_map_eq_zero`, `isLiminfModulus_genKM_special`,
  and `liminf_norm_genKM_sub_map_eq_zero_special`.

## Main declarations

- `norm_genKM_sub_le_of_series_bounds`, `norm_genKM_sub_le_M0`, `norm_genKM_le_M`,
  `norm_genKM_sub_le_and_norm_le`
- `genKMOmega`, `genKMOmegaSpecial`, `genKMOmegaHilbert`, `genKMOmegaSpecial_hilbert`,
  `genKMLiminfModulus`
- `mul_div_add_mem_Ico`, `isLiminfModulus_genKM`, `liminf_norm_genKM_sub_map_eq_zero`,
  `isLiminfModulus_genKM_special`, `liminf_norm_genKM_sub_map_eq_zero_special`

## Source correspondence

- `main.tex` (`arXiv:2501.09523v2`, Subsections 3.2, 6.1, and
  Section 6):
  - `\label{lemma-upper-bound-xnz}`: `norm_genKM_sub_le_of_series_bounds`.
  - `\label{def-Pk}`: `genKMOmega`.
  - `\label{def-Ptk-nice-modulus}`: `genKMOmegaSpecial`.
  - `\label{cor-Hilbert-spaces}` ($\tilde{\Omega}$ formula): `genKMOmegaHilbert`,
    `genKMOmegaSpecial_hilbert`.
  - `\label{def-modulus-liminf}`, `\label{def-modulus-liminf-eta-special}`: `genKMLiminfModulus`.
  - `\label{lemma-M-upper-bound-xnz-xn}`: `norm_genKM_sub_le_M0`, `norm_genKM_le_M`,
    `norm_genKM_sub_le_and_norm_le`.
  - `\label{xn-modulus-liminf}`: `isLiminfModulus_genKM`, `liminf_norm_genKM_sub_map_eq_zero`.
  - `\label{xn-modulus-liminf-eta-special}`: `isLiminfModulus_genKM_special`,
    `liminf_norm_genKM_sub_map_eq_zero_special`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09523

open Filter Finset Set

section IterateBounds

/-- Given series Cauchy moduli $\sigma_1, \sigma_3$ and infinite-sum bounds
$\sum_{n=0}^\infty (1 - \alpha_n - \beta_n) \le M_{\alpha,\beta}$ and
$\sum_{n=0}^\infty \|r_n\| \le M_r$, every iterate $x_n$ satisfies
$\|x_n - z\| \le \|x - z\| + M_{\alpha,\beta} \|z\| + M_r$ for any fixed point $z$ of $T$. -/
theorem norm_genKM_sub_le_of_series_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {σ₁ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃) {M_αβ M_r : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (x : X) {z : X} (hz : z ∈ Function.fixedPoints T) (n : ℕ) :
    ‖genKM T α β r x n - z‖ ≤ ‖x - z‖ + (M_αβ : ℝ) * ‖z‖ + (M_r : ℝ) := by
  have hub := norm_genKM_sub_le_genKMUpperBound hT hα hβ hαβ r x z n
  rw [genKMUpperBound_def] at hub
  have hTz : T z = z := hz
  rw [hTz, sub_self, norm_zero] at hub
  have hsum0 : ∑ i ∈ Finset.range n, β i * (0 : ℝ) = 0 := by simp
  have hsum1 : ∑ i ∈ Finset.range n, (1 - α i - β i) * ‖z‖ ≤ (M_αβ : ℝ) * ‖z‖ := by
    rw [← Finset.sum_mul]
    have hle := sum_le_of_isSeriesCauchyModulus_of_tsum_le
      (fun i ↦ by linarith [hαβ i]) hC1 hM_αβ (Finset.range n)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg z)
  have hsum2 : ∑ i ∈ Finset.range n, ‖r i‖ ≤ (M_r : ℝ) :=
    sum_le_of_isSeriesCauchyModulus_of_tsum_le (fun i ↦ norm_nonneg (r i)) hC3 hM_r
      (Finset.range n)
  linarith

/-- Uniform distance bound $\|x_n - z\| \le M_0$ where $M_0 = b + M_{\alpha,\beta} b + M_r$ and
$\max(\|x - z\|, \|z\|) \le b$. -/
theorem norm_genKM_sub_le_M0 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {σ₁ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃) {M_αβ M_r b M₀ : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    {x z : X} (hz : z ∈ Function.fixedPoints T) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (n : ℕ) :
    ‖genKM T α β r x n - z‖ ≤ (M₀ : ℝ) := by
  have hstep := norm_genKM_sub_le_of_series_bounds hT hα hβ hαβ hC1 hC3 hM_αβ hM_r x hz n
  have hxz : ‖x - z‖ ≤ (b : ℝ) := (le_max_left _ _).trans hb
  have hz_le : ‖z‖ ≤ (b : ℝ) := (le_max_right _ _).trans hb
  have hmul : (M_αβ : ℝ) * ‖z‖ ≤ (M_αβ : ℝ) * (b : ℝ) :=
    mul_le_mul_of_nonneg_left hz_le (Nat.cast_nonneg M_αβ)
  subst hM₀
  push_cast
  linarith

/-- Uniform iterate norm bound $\|x_n\| \le M$ where $M_0 = b + M_{\alpha,\beta} b + M_r$ and
$M = M_0 + b$. -/
theorem norm_genKM_le_M {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {σ₁ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃) {M_αβ M_r b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    {x z : X} (hz : z ∈ Function.fixedPoints T) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (hM : M = M₀ + b) (n : ℕ) :
    ‖genKM T α β r x n‖ ≤ (M : ℝ) := by
  have hxnz := norm_genKM_sub_le_M0 hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ n
  have hz_le : ‖z‖ ≤ (b : ℝ) := (le_max_right _ _).trans hb
  have htri : ‖genKM T α β r x n‖ ≤ ‖genKM T α β r x n - z‖ + ‖z‖ := by
    simpa [sub_add_cancel] using norm_add_le (genKM T α β r x n - z) z
  subst hM
  push_cast
  linarith

/-- Combined iterate distance and norm bounds $\|x_n - z\| \le M_0$ and $\|x_n\| \le M$. -/
theorem norm_genKM_sub_le_and_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {σ₁ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃) {M_αβ M_r b M₀ M : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    {x z : X} (hz : z ∈ Function.fixedPoints T) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) (hM : M = M₀ + b) (n : ℕ) :
    ‖genKM T α β r x n - z‖ ≤ (M₀ : ℝ) ∧ ‖genKM T α β r x n‖ ≤ (M : ℝ) :=
  ⟨norm_genKM_sub_le_M0 hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ n,
   norm_genKM_le_M hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ hM n⟩

end IterateBounds

section LiminfCombinators

/-- The auxiliary function
$\Omega(k) = \left\lceil \frac{(M_0 + M_{\alpha,\beta} b + M_r + 1)(k + 1)}
{\eta(1 / (M_0 (k + 1)))} \right\rceil$ entering the uniform rates for a general modulus of
uniform convexity $\eta$. -/
noncomputable def genKMOmega (η : ℝ → ℝ) (b M_αβ M_r M₀ : ℕ) (k : ℕ) : ℕ :=
  Nat.ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
    η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))))

/-- Definitional equality for `genKMOmega`. -/
theorem genKMOmega_def (η : ℝ → ℝ) (b M_αβ M_r M₀ : ℕ) :
    genKMOmega η b M_αβ M_r M₀ = fun k : ℕ ↦
      Nat.ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))) := by
  rfl

/-- Pointwise evaluation formula for `genKMOmega`. -/
@[simp, grind =]
theorem genKMOmega_apply (η : ℝ → ℝ) (b M_αβ M_r M₀ k : ℕ) :
    genKMOmega η b M_αβ M_r M₀ k =
      Nat.ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))) := by
  rfl

/-- The refined auxiliary function
$\tilde{\Omega}(k) = \left\lceil \frac{(M_0 + M_{\alpha,\beta} b + M_r + 1)(k + 1)}
{2 \tilde{\eta}(1 / (M_0 (k + 1)))} \right\rceil$ for moduli factoring as
$\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone. -/
noncomputable def genKMOmegaSpecial (η_tilde : ℝ → ℝ) (b M_αβ M_r M₀ : ℕ) (k : ℕ) : ℕ :=
  Nat.ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
    (2 * η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))))

/-- Definitional equality for `genKMOmegaSpecial`. -/
theorem genKMOmegaSpecial_def (η_tilde : ℝ → ℝ) (b M_αβ M_r M₀ : ℕ) :
    genKMOmegaSpecial η_tilde b M_αβ M_r M₀ = fun k : ℕ ↦
      Nat.ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        (2 * η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))))) := by
  rfl

/-- Pointwise evaluation formula for `genKMOmegaSpecial`. -/
@[simp, grind =]
theorem genKMOmegaSpecial_apply (η_tilde : ℝ → ℝ) (b M_αβ M_r M₀ k : ℕ) :
    genKMOmegaSpecial η_tilde b M_αβ M_r M₀ k =
      Nat.ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
        (2 * η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))))) := by
  rfl

/-- The quadratic Hilbert-space auxiliary function
$\tilde{\Omega}(k) = 4 M_0 (M_0 + M_{\alpha,\beta} b + M_r + 1)(k + 1)^2$. -/
def genKMOmegaHilbert (b M_αβ M_r M₀ : ℕ) (k : ℕ) : ℕ :=
  4 * M₀ * (M₀ + M_αβ * b + M_r + 1) * (k + 1) ^ 2

/-- Definitional equality for `genKMOmegaHilbert`. -/
theorem genKMOmegaHilbert_def (b M_αβ M_r M₀ : ℕ) :
    genKMOmegaHilbert b M_αβ M_r M₀ = fun k ↦
      4 * M₀ * (M₀ + M_αβ * b + M_r + 1) * (k + 1) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `genKMOmegaHilbert`. -/
@[simp, grind =]
theorem genKMOmegaHilbert_apply (b M_αβ M_r M₀ k : ℕ) :
    genKMOmegaHilbert b M_αβ M_r M₀ k =
      4 * M₀ * (M₀ + M_αβ * b + M_r + 1) * (k + 1) ^ 2 := by
  rfl

/-- For $\tilde{\eta}(\varepsilon) = \varepsilon / 8$ and $M_0 \ge 1$, `genKMOmegaSpecial`
simplifies to the quadratic polynomial `genKMOmegaHilbert`. -/
theorem genKMOmegaSpecial_hilbert (b M_αβ M_r : ℕ) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (k : ℕ) :
    genKMOmegaSpecial (fun ε ↦ ε / 8) b M_αβ M_r M₀ k = genKMOmegaHilbert b M_αβ M_r M₀ k := by
  rw [genKMOmegaSpecial_apply, genKMOmegaHilbert_apply]
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hval : (((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) /
      (2 * ((1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) / 8)) =
      ((4 * M₀ * (M₀ + M_αβ * b + M_r + 1) * (k + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    field_simp [hM₀_ne, hk_ne]
    ring
  rw [hval, Nat.ceil_natCast]

/-- The modulus of liminf $\Delta(k, L) = \sigma_2(\Omega(k) + L)$. -/
def genKMLiminfModulus (σ₂ Ω : ℕ → ℕ) (k L : ℕ) : ℕ :=
  σ₂ (Ω k + L)

/-- Definitional equality for `genKMLiminfModulus`. -/
theorem genKMLiminfModulus_def (σ₂ Ω : ℕ → ℕ) :
    genKMLiminfModulus σ₂ Ω = fun k L ↦ σ₂ (Ω k + L) := by
  rfl

/-- Pointwise evaluation formula for `genKMLiminfModulus`. -/
@[simp, grind =]
theorem genKMLiminfModulus_apply (σ₂ Ω : ℕ → ℕ) (k L : ℕ) :
    genKMLiminfModulus σ₂ Ω k L = σ₂ (Ω k + L) := by
  rfl

end LiminfCombinators

section LiminfProofs

/-- If $a, b \in [0, 1]$ satisfy $0 < a + b \le 1$, then $a b / (a + b) \in [0, 1)$. -/
theorem mul_div_add_mem_Ico {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a + b ≤ 1) (hpos : 0 < a + b) :
    a * b / (a + b) ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨div_nonneg (mul_nonneg ha.1 hb.1) hpos.le, (div_lt_one hpos).mpr ?_⟩
  nlinarith [ha.1, hb.1, hab, sq_nonneg (a - b)]

private lemma norm_genKM_succ_sub_le_combo_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : X → X) {α β : ℕ → ℝ} (hαβ : ∀ n, α n + β n ≤ 1)
    (r : ℕ → X) (x z : X) (n : ℕ) :
    ‖genKM T α β r x (n + 1) - z‖ ≤
      ‖α n • genKM T α β r x n + β n • T (genKM T α β r x n) - (α n + β n) • z‖ +
        (1 - α n - β n) * ‖z‖ + ‖r n‖ := by
  set y : X := genKM T α β r x n
  have hrew : genKM T α β r x (n + 1) - z =
      (α n • y + β n • T y - (α n + β n) • z) - (1 - α n - β n) • z + r n := by
    rw [genKM_succ]
    change α n • y + β n • T y + r n - z =
      (α n • y + β n • T y - (α n + β n) • z) - (1 - α n - β n) • z + r n
    module
  have htri : ‖genKM T α β r x (n + 1) - z‖ ≤
      ‖α n • y + β n • T y - (α n + β n) • z‖ + ‖(1 - α n - β n) • z‖ + ‖r n‖ := by
    rw [hrew]
    linarith [norm_add_le
        ((α n • y + β n • T y - (α n + β n) • z) - (1 - α n - β n) • z) (r n),
      norm_sub_le (α n • y + β n • T y - (α n + β n) • z) ((1 - α n - β n) • z)]
  have hsmul : ‖(1 - α n - β n) • z‖ = (1 - α n - β n) * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hαβ n])]
  linarith

private lemma telescope_Icc_le {u d e : ℕ → ℝ} {L N : ℕ} (hLN : L ≤ N)
    (hstep : ∀ n ∈ Finset.Icc L N, u (n + 1) ≤ u n - d n + e n) :
    u (N + 1) ≤ u L - (∑ n ∈ Finset.Icc L N, d n) + ∑ n ∈ Finset.Icc L N, e n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hLN
  induction m with
  | zero =>
    have h0 := hstep L (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton] at h0 ⊢
    linarith
  | succ m ih =>
    have ih' := ih (Nat.le_add_right L m) fun n hn ↦ hstep n (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Nat.le_succ _)⟩)
    have hlast := hstep (L + m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hsum_d : ∑ n ∈ Finset.Icc L (L + (m + 1)), d n =
        (∑ n ∈ Finset.Icc L (L + m), d n) + d (L + m + 1) := by
      rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega : L ≤ L + m + 1)]
    have hsum_e : ∑ n ∈ Finset.Icc L (L + (m + 1)), e n =
        (∑ n ∈ Finset.Icc L (L + m), e n) + e (L + m + 1) := by
      rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega : L ≤ L + m + 1)]
    rw [hsum_d, hsum_e, ← Nat.add_assoc]
    linarith

private lemma isLiminfModulus_of_combo_descent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ Ω : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) (hM₀ : M₀ = b + M_αβ * b + M_r)
    (c : ℕ → ℝ) (hc_pos : ∀ k, 0 < c k)
    (hΩ : ∀ k, ((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) ≤ (Ω k : ℝ) * c k)
    (hdesc : ∀ k n : ℕ, 1 / ((k : ℝ) + 1) ≤ ‖genKM T α β r x n - T (genKM T α β r x n)‖ →
      ‖α n • genKM T α β r x n + β n • T (genKM T α β r x n) - (α n + β n) • z‖ ≤
        ‖genKM T α β r x n - z‖ - c k * (α n * β n / (α n + β n))) :
    IsLiminfModulus (fun n ↦ ‖genKM T α β r x n - T (genKM T α β r x n)‖)
      (genKMLiminfModulus σ₂ Ω) := by
  rw [isLiminfModulus_iff]
  intro k L
  by_contra! hcontra
  set Δ := genKMLiminfModulus σ₂ Ω k L
  have hmem_Ico : ∀ n, α n * β n / (α n + β n) ∈ Set.Ico (0 : ℝ) 1 :=
    fun n ↦ mul_div_add_mem_Ico (hα n) (hβ n) (hαβ n) (hC2_pos n)
  have hσ₂_ge : Ω k + L ≤ Δ :=
    le_of_isRateOfDivergence_of_mem_Ico hmem_Ico hC2_div (Ω k + L)
  have hL_le : L ≤ Δ := by omega
  have hstep : ∀ n ∈ Finset.Icc L Δ,
      ‖genKM T α β r x (n + 1) - z‖ ≤
        ‖genKM T α β r x n - z‖ - c k * (α n * β n / (α n + β n)) +
          ((1 - α n - β n) * ‖z‖ + ‖r n‖) := by
    intro n hn
    have hn_Icc : n ∈ Set.Icc L Δ := Finset.mem_Icc.mp hn
    have hge := hcontra n hn_Icc
    have h1 := norm_genKM_succ_sub_le_combo_add T hαβ r x z n
    have h2 := hdesc k n hge
    linarith
  have htel := telescope_Icc_le
    (u := fun n ↦ ‖genKM T α β r x n - z‖)
    (d := fun n ↦ c k * (α n * β n / (α n + β n)))
    (e := fun n ↦ (1 - α n - β n) * ‖z‖ + ‖r n‖) hL_le hstep
  have hxL : ‖genKM T α β r x L - z‖ ≤ (M₀ : ℝ) :=
    norm_genKM_sub_le_M0 hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ L
  have hz_le : ‖z‖ ≤ (b : ℝ) := (le_max_right _ _).trans hb
  have herr_sum : ∑ n ∈ Finset.Icc L Δ, ((1 - α n - β n) * ‖z‖ + ‖r n‖) ≤
      (M_αβ : ℝ) * (b : ℝ) + (M_r : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hs1 := sum_le_of_isSeriesCauchyModulus_of_tsum_le
      (fun n ↦ by linarith [hαβ n]) hC1 hM_αβ (Finset.Icc L Δ)
    have hs3 := sum_le_of_isSeriesCauchyModulus_of_tsum_le
      (fun n ↦ norm_nonneg (r n)) hC3 hM_r (Finset.Icc L Δ)
    have h1 : (∑ n ∈ Finset.Icc L Δ, (1 - α n - β n)) * ‖z‖ ≤ (M_αβ : ℝ) * (b : ℝ) :=
      (mul_le_mul_of_nonneg_right hs1 (norm_nonneg z)).trans
        (mul_le_mul_of_nonneg_left hz_le (Nat.cast_nonneg M_αβ))
    linarith
  have hdiv_sum : (Ω k : ℝ) ≤ ∑ n ∈ Finset.Icc L Δ, (α n * β n / (α n + β n)) := by
    set g : ℕ → ℝ := fun n ↦ α n * β n / (α n + β n)
    have hsplit : ∑ n ∈ Finset.range (Δ + 1), g n =
        (∑ n ∈ Finset.range L, g n) + ∑ n ∈ Finset.Icc L Δ, g n := by
      rw [← Finset.sum_range_add_sum_Ico g (by omega : L ≤ Δ + 1)]
      congr 1
    have htot : ((Ω k + L : ℕ) : ℝ) ≤ ∑ n ∈ Finset.range (Δ + 1), g n := hC2_div (Ω k + L)
    have hpref : ∑ n ∈ Finset.range L, g n ≤ (L : ℝ) := by
      calc ∑ n ∈ Finset.range L, g n
          ≤ ∑ _n ∈ Finset.range L, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ (hmem_Ico n).2.le
        _ = (L : ℝ) := by simp
    push_cast at htot
    linarith
  have hdesc_sum : ((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc L Δ, c k * (α n * β n / (α n + β n)) := by
    rw [← Finset.mul_sum, mul_comm (c k)]
    exact (hΩ k).trans (mul_le_mul_of_nonneg_right hdiv_sum (hc_pos k).le)
  have hnn : 0 ≤ ‖genKM T α β r x (Δ + 1) - z‖ := norm_nonneg _
  have hcast : ((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) =
      (M₀ : ℝ) + (M_αβ : ℝ) * (b : ℝ) + (M_r : ℝ) + 1 := by push_cast; ring
  linarith

/-- Modulus of liminf $\Delta(k, L) = \sigma_2(\Omega(k) + L)$ for $(\|x_n - T(x_n)\|)$ in a
uniformly convex normed space with modulus $\eta$. -/
theorem isLiminfModulus_genKM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) :
    IsLiminfModulus (fun n ↦ ‖genKM T α β r x n - T (genKM T α β r x n)‖)
      (genKMLiminfModulus σ₂ (genKMOmega η b M_αβ M_r M₀)) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₀)
  have hε_pos : ∀ k : ℕ, 0 < 1 / ((M₀ : ℝ) * ((k : ℝ) + 1)) := fun k ↦ by positivity
  have hε_le : ∀ k : ℕ, 1 / ((M₀ : ℝ) * ((k : ℝ) + 1)) ≤ 2 := fun k ↦ by
    have hden : (1 : ℝ) ≤ (M₀ : ℝ) * ((k : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₀)
      have h2 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      nlinarith
    exact (div_le_one (by positivity)).mpr hden |>.trans (by norm_num)
  refine isLiminfModulus_of_combo_descent hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r
    hb hM₀ (fun k ↦ η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1))
    (fun k ↦ div_pos (hη.pos (hε_pos k) (hε_le k)) (by positivity)) ?_ ?_
  · intro k
    rw [genKMOmega_apply]
    set ηk : ℝ := η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))
    have hηk : 0 < ηk := hη.pos (hε_pos k) (hε_le k)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hceil := Nat.le_ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) / ηk)
    have hmul := mul_le_mul_of_nonneg_right hceil (div_nonneg hηk.le hk1.le)
    have hcancel : ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) / ηk) *
        (ηk / ((k : ℝ) + 1)) = ((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) := by
      field_simp [hηk.ne', hk1.ne']
    linarith
  · intro k n hge
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hθ : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hfix := norm_genKM_sub_map_le_of_mem_fixedPoints hT α β r x hz n
    have hxnz_ge : (1 / ((k : ℝ) + 1)) / 2 ≤ ‖genKM T α β r x n - z‖ := by linarith
    have hxnz_pos : 0 < ‖genKM T α β r x n - z‖ := by linarith
    have hxnz_le : ‖genKM T α β r x n - z‖ ≤ (M₀ : ℝ) :=
      norm_genKM_sub_le_M0 hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ n
    have hbasic := norm_genKM_combo_sub_le_basic hη hT hα hβ hαβ hz (hC2_pos n)
      hxnz_pos hM₀_pos hθ le_rfl hxnz_le hge
    have harg : (1 / ((k : ℝ) + 1)) / (M₀ : ℝ) = 1 / ((M₀ : ℝ) * ((k : ℝ) + 1)) := by
      rw [div_div, mul_comm]
    rw [harg] at hbasic
    have hηk : 0 < η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) := hη.pos (hε_pos k) (hε_le k)
    have hquo_nn : 0 ≤ α n * β n / (α n + β n) :=
      div_nonneg (mul_nonneg (hα n).1 (hβ n).1) (hC2_pos n).le
    have hcoef_le : (η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1)) *
        (α n * β n / (α n + β n)) ≤
        (2 * ‖genKM T α β r x n - z‖ * α n * β n / (α n + β n)) *
          η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) := by
      have h2x : 1 / ((k : ℝ) + 1) ≤ 2 * ‖genKM T α β r x n - z‖ := by linarith
      have hm := mul_le_mul_of_nonneg_right h2x (mul_nonneg hquo_nn hηk.le)
      linarith [show (1 / ((k : ℝ) + 1)) * ((α n * β n / (α n + β n)) *
          η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))) =
          (η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1)) *
            (α n * β n / (α n + β n)) by ring,
        show (2 * ‖genKM T α β r x n - z‖) * ((α n * β n / (α n + β n)) *
          η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))) =
          (2 * ‖genKM T α β r x n - z‖ * α n * β n / (α n + β n)) *
            η (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) by ring]
    linarith

/-- Qualitative consequence $\liminf_{n \to \infty} \|x_n - T(x_n)\| = 0$ accompanying
`isLiminfModulus_genKM`. -/
theorem liminf_norm_genKM_sub_map_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ n, α n + β n ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {σ₁ σ₂ σ₃ : ℕ → ℕ}
    (hC1 : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁)
    (hC2_pos : ∀ n, 0 < α n + β n)
    (hC2_div : IsRateOfDivergence (fun n ↦ α n * β n / (α n + β n)) σ₂)
    (hC3 : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃)
    {M_αβ M_r b M₀ : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) :
    Filter.liminf (fun n ↦ ‖genKM T α β r x n - T (genKM T α β r x n)‖) Filter.atTop = 0 :=
  liminf_eq_zero_of_isLiminfModulus (fun _ ↦ norm_nonneg _)
    (isLiminfModulus_genKM hη hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r hb_pos hb hM₀)

/-- Refined modulus of liminf $\tilde{\Delta}(k, L) = \sigma_2(\tilde{\Omega}(k) + L)$ when
$\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone on
$(0, 2]$. -/
theorem isLiminfModulus_genKM_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
    {M_αβ M_r b M₀ : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) :
    IsLiminfModulus (fun n ↦ ‖genKM T α β r x n - T (genKM T α β r x n)‖)
      (genKMLiminfModulus σ₂ (genKMOmegaSpecial η_tilde b M_αβ M_r M₀)) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₀)
  have hε_pos : ∀ k : ℕ, 0 < 1 / ((M₀ : ℝ) * ((k : ℝ) + 1)) := fun k ↦ by positivity
  have hε_le : ∀ k : ℕ, 1 / ((M₀ : ℝ) * ((k : ℝ) + 1)) ≤ 2 := fun k ↦ by
    have hden : (1 : ℝ) ≤ (M₀ : ℝ) * ((k : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₀)
      have h2 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      nlinarith
    exact (div_le_one (by positivity)).mpr hden |>.trans (by norm_num)
  have hηt_pos : ∀ k : ℕ, 0 < η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) := by
    intro k
    have hpos := hη.pos (hε_pos k) (hε_le k)
    rw [hdecomp _ ⟨hε_pos k, hε_le k⟩] at hpos
    exact pos_of_mul_pos_right hpos (hε_pos k).le
  refine isLiminfModulus_of_combo_descent hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3 hM_αβ hM_r
    hb hM₀ (fun k ↦ 2 * η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1))
    (fun k ↦ div_pos (mul_pos two_pos (hηt_pos k)) (by positivity)) ?_ ?_
  · intro k
    rw [genKMOmegaSpecial_apply]
    set ηtk : ℝ := η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1)))
    have hηtk : 0 < ηtk := hηt_pos k
    have h2ηt : 0 < 2 * ηtk := mul_pos two_pos hηtk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hceil := Nat.le_ceil ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) / (2 * ηtk))
    have hmul := mul_le_mul_of_nonneg_right hceil (div_nonneg h2ηt.le hk1.le)
    have hcancel : ((((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) / (2 * ηtk)) *
        (2 * ηtk / ((k : ℝ) + 1)) = ((M₀ + M_αβ * b + M_r + 1 : ℕ) : ℝ) := by
      field_simp [hηtk.ne', hk1.ne']
    linarith
  · intro k n hge
    have hθ : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hxnz_le : ‖genKM T α β r x n - z‖ ≤ (M₀ : ℝ) :=
      norm_genKM_sub_le_M0 hT hα hβ hαβ hC1 hC3 hM_αβ hM_r hz hb hM₀ n
    have hspec := norm_genKM_combo_sub_le_special hη hT hα hβ hαβ hz (hC2_pos n) hdecomp hmono
      hM₀_pos hθ hxnz_le hge
    have harg : (1 / ((k : ℝ) + 1)) / (M₀ : ℝ) = 1 / ((M₀ : ℝ) * ((k : ℝ) + 1)) := by
      rw [div_div, mul_comm]
    rw [harg] at hspec
    have heq : (2 * (1 / ((k : ℝ) + 1)) * α n * β n / (α n + β n)) *
        η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) =
        (2 * η_tilde (1 / ((M₀ : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1)) *
          (α n * β n / (α n + β n)) := by
      ring
    linarith

/-- Qualitative consequence $\liminf_{n \to \infty} \|x_n - T(x_n)\| = 0$ accompanying
`isLiminfModulus_genKM_special`. -/
theorem liminf_norm_genKM_sub_map_eq_zero_special {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {η η_tilde : ℝ → ℝ} (hη : IsUniformConvexModulus X η)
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
    {M_αβ M_r b M₀ : ℕ}
    (hM_αβ : ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ))
    (hM_r : ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ))
    (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ))
    (hM₀ : M₀ = b + M_αβ * b + M_r) :
    Filter.liminf (fun n ↦ ‖genKM T α β r x n - T (genKM T α β r x n)‖) Filter.atTop = 0 :=
  liminf_eq_zero_of_isLiminfModulus (fun _ ↦ norm_nonneg _)
    (isLiminfModulus_genKM_special hη hdecomp hmono hT hα hβ hαβ hz hC1 hC2_pos hC2_div hC3
      hM_αβ hM_r hb_pos hb hM₀)

end LiminfProofs

end Papers.arxiv_2501_09523
