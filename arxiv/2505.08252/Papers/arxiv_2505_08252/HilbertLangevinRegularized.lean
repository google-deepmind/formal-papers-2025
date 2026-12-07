module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v1,
   https://arxiv.org/abs/2505.08252v1, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import Papers.arxiv_2505_08252.ScalarLangevin

import Papers.arxiv_2505_08252.HilbertOperatorCalculus
import Papers.arxiv_2505_08252.SpectralSeriesEstimates
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Hilbert-Space Fractional Langevin Solution and Regularized Well-Posedness

Constructs the eigenfunction expansion solution (Eq. (1.2)) of the Hilbert-space Cauchy
problem (Eq. (1.1)), proves its regularity (`u ∈ C([0, T]; H)`, `u(t) ∈ D(A)`,
`A u ∈ C([0, T]; H)`, and regularized Caputo derivative `D_t^α u ∈ C([0, T]; H)`), and establishes
existence and uniqueness in the regularized Caputo sense for all `f ∈ C([0, T]; D(A^ε))`.

## Main declarations

* `Papers.arxiv_2505_08252.hilbertLangevinSol`,
  `Papers.arxiv_2505_08252.hilbertLangevinAlphaDeriv`,
  `Papers.arxiv_2505_08252.hilbertLangevinApplyBetaDeriv`: eigenfunction expansion (Eq. (1.2)),
  regularized Caputo $\alpha$-derivative (Eq. (3.7)), and regularized Caputo
  $\beta$-derivative series of $A u$.
* `Papers.arxiv_2505_08252.hilbertLangevinSol_zero`,
  `Papers.arxiv_2505_08252.inner_hilbertLangevinSol`,
  `Papers.arxiv_2505_08252.continuousOn_hilbertLangevinSol`,
  `Papers.arxiv_2505_08252.hilbertLangevinSol_mem_domain`,
  `Papers.arxiv_2505_08252.apply_hilbertLangevinSol`,
  `Papers.arxiv_2505_08252.continuousOn_apply_hilbertLangevinSol`: initial value, Fourier
  coefficients, continuity, operator-domain membership, and continuity of `A u`.
* `Papers.arxiv_2505_08252.IsRegularizedHilbertLangevinSol`,
  `Papers.arxiv_2505_08252.hilbertLangevinSol_isRegularizedHilbertLangevinSol`,
  `Papers.arxiv_2505_08252.eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol`:
  existence and uniqueness of regularized Caputo solutions for all continuous
  `f ∈ C([0, T]; D(A^ε))`, with separated continuous regularized $\beta$-derivatives on $(0, T]$.

## Source correspondence

* `main.tex`: Section 1 (Eq. (1.1), Definition 1.1,
  Theorem 1.2, Eq. (1.2)), Section 3 (Eq. (3.1), Eq. (3.2), Eq. (3.3),
  Eq. (3.4), Eq. (3.7)).
-/

public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval _root_.LinearPMap NNReal _root_.Real

section Definitions

/-- **Eigenfunction expansion solution** (Eq. (1.2)) of the Hilbert-space fractional
Langevin Cauchy problem (Eq. (1.1)):
$$u(t) = \sum_{k=0}^\infty \left[\varphi_k E_{\alpha, 1}(-\lambda_k t^\alpha) +
  (\psi_k + \lambda_k \varphi_k) t^\alpha E_{\alpha, \alpha + 1}(-\lambda_k t^\alpha) +
  \int_0^t (t - \eta)^{\alpha + \beta - 1} E_{\alpha, \alpha + \beta}(-\lambda_k(t - \eta)^\alpha)
  f_k(\eta)\,\mathrm{d}\eta\right] v_k.$$ -/
@[expose] def hilbertLangevinSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α β : ℝ) (φ ψ : H) (f : ℝ → H) (t : ℝ) : H :=
  ∑' k : ℕ, Complex.scalarLangevinSol α β (lam k) ⟪v k, φ⟫_ℂ ⟪v k, ψ⟫_ℂ
    (fun η ↦ ⟪v k, f η⟫_ℂ) t • v k

theorem hilbertLangevinSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α β : ℝ) (φ ψ : H) (f : ℝ → H) (t : ℝ) :
    hilbertLangevinSol v lam α β φ ψ f t =
      ∑' k : ℕ, Complex.scalarLangevinSol α β (lam k) ⟪v k, φ⟫_ℂ ⟪v k, ψ⟫_ℂ
        (fun η ↦ ⟪v k, f η⟫_ℂ) t • v k :=
  rfl

/-- **Regularized Caputo $\alpha$-derivative series** (Eq. (3.7)):
$$g(t) = \sum_{k=0}^\infty \left[\psi_k E_{\alpha, 1}(-\lambda_k t^\alpha) +
  \int_0^t (t - \eta)^{\beta - 1} E_{\alpha, \beta}(-\lambda_k(t - \eta)^\alpha)
  f_k(\eta)\,\mathrm{d}\eta\right] v_k.$$ -/
@[expose] def hilbertLangevinAlphaDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α β : ℝ) (ψ : H) (f : ℝ → H) (t : ℝ) : H :=
  ∑' k : ℕ, (⟪v k, ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam k * t ^ α : ℝ) : ℂ)) +
    ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v k, f η⟫_ℂ)) • v k

theorem hilbertLangevinAlphaDeriv_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α β : ℝ) (ψ : H) (f : ℝ → H) (t : ℝ) :
    hilbertLangevinAlphaDeriv v lam α β ψ f t =
      ∑' k : ℕ, (⟪v k, ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam k * t ^ α : ℝ) : ℂ)) +
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v k, f η⟫_ℂ)) • v k :=
  rfl

/-- At `t = 0`, `hilbertLangevinSol` equals `φ` when `α ≠ 0`. -/
theorem hilbertLangevinSol_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) (φ ψ : H) (f : ℝ → H) :
    hilbertLangevinSol v lam α β φ ψ f 0 = φ := by
  have hhas : HasSum (fun k : ℕ ↦ Complex.scalarLangevinSol α β (lam k) ⟪v k, φ⟫_ℂ ⟪v k, ψ⟫_ℂ
      (fun η ↦ ⟪v k, f η⟫_ℂ) 0 • v k) φ :=
    (v.hasSum_repr φ).congr_fun fun k ↦ by
      rw [Complex.scalarLangevinSol_zero hα, v.repr_apply_apply]
  exact hhas.tsum_eq

/-- At `t = 0`, `hilbertLangevinAlphaDeriv` equals `ψ` when `α ≠ 0`. -/
theorem hilbertLangevinAlphaDeriv_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) (ψ : H) (f : ℝ → H) :
    hilbertLangevinAlphaDeriv v lam α β ψ f 0 = ψ := by
  have hhas : HasSum (fun k : ℕ ↦
      (⟪v k, ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam k * (0 : ℝ) ^ α : ℝ) : ℂ)) +
        ∫ η in (0 : ℝ)..(0 : ℝ), ((0 - η) ^ (β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * (0 - η) ^ α : ℝ) : ℂ)) *
            ⟪v k, f η⟫_ℂ)) • v k) ψ :=
    (v.hasSum_repr ψ).congr_fun fun k ↦ by
      simp [Real.zero_rpow hα, v.repr_apply_apply]
  exact hhas.tsum_eq

end Definitions

section ContinuityAndDomain

private lemma summable_and_tsum_norm_sq_scalarLangevinSol_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (φ ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ,
      (∀ t ∈ Icc 0 T, Summable fun k : ℕ ↦ ‖Complex.scalarLangevinSol α β (lam k) ⟪v k, φ⟫_ℂ
        ⟪v k, ψ⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ) t‖ ^ 2) ∧
      (∀ t ∈ Icc 0 T, ∑' k : ℕ, ‖Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), φ⟫_ℂ
        ⟪v (k + N), ψ⟫_ℂ (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2 < δ) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact ⟨0, fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2)),
      fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))⟩
  let C₁ : ℝ := mlNegConst hα 1
  let C₂ : ℝ := mlNegConst hα (α + 1)
  have hC₁ : 0 < C₁ := mlNegConst_pos hα 1
  have hC₂ : 0 < C₂ := mlNegConst_pos hα (α + 1)
  have hφ_sum : Summable fun k : ℕ ↦ ‖⟪v k, φ⟫_ℂ‖ ^ 2 := v.summable_norm_sq_inner φ
  have hψ_sum : Summable fun k : ℕ ↦ ‖⟪v k, ψ⟫_ℂ‖ ^ 2 := v.summable_norm_sq_inner ψ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tsum_tail_zero hφ_sum)).2
      (δ / (9 * (C₁ + C₂) ^ 2 + 1)) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tsum_tail_zero hψ_sum)).2
      (δ / (9 * (C₂ * T ^ α) ^ 2 + 1)) (by positivity))
  obtain ⟨N₃, hN₃⟩ := exists_tsum_norm_rpow_mittagLeffler_integral_tail_lt v hlam hα
    (add_pos hα.1 hβ.1) (α + β) hf_cont (by positivity : 0 < δ / 9)
  let N : ℕ := max N₁ (max N₂ N₃)
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hmain : ∀ t ∈ Icc 0 T,
      (Summable fun k : ℕ ↦ ‖Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), φ⟫_ℂ
        ⟪v (k + N), ψ⟫_ℂ (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2) ∧
      ∑' k : ℕ, ‖Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), φ⟫_ℂ
        ⟪v (k + N), ψ⟫_ℂ (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2 < δ := by
    intro t ht
    let a : ℕ → ℂ := fun k ↦ ⟪v (k + N), φ⟫_ℂ *
      (Complex.mittagLeffler (α : ℂ) 1 (-((lam (k + N) * t ^ α : ℝ) : ℂ)) +
        ((lam (k + N) * t ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam (k + N) * t ^ α : ℝ) : ℂ)))
    let b : ℕ → ℂ := fun k ↦ ⟪v (k + N), ψ⟫_ℂ * (((t ^ α : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam (k + N) * t ^ α : ℝ) : ℂ)))
    let c0 : ℕ → ℂ := fun k ↦ ∫ η in (0 : ℝ)..t, ((t - η) ^ (α + β - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
        (-((lam k * (t - η) ^ α : ℝ) : ℂ)) * ⟪v k, f η⟫_ℂ)
    let c : ℕ → ℂ := fun k ↦ c0 (k + N)
    have ha_bd : ∀ k : ℕ, ‖a k‖ ^ 2 ≤ (C₁ + C₂) ^ 2 * ‖⟪v (k + N), φ⟫_ℂ‖ ^ 2 := fun k ↦ by
      have h1 : ‖a k‖ ≤ (C₁ + C₂) * ‖⟪v (k + N), φ⟫_ℂ‖ := by
        dsimp only [a]; rw [norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add
          (norm_mittagLeffler_neg_mul_rpow_le hα 1 (hlam (k + N)) ht.1) ?_)) (norm_nonneg _)
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (hlam (k + N)) (Real.rpow_nonneg ht.1 _))]
        exact norm_lam_rpow_mul_mittagLeffler_neg_le hα (α + 1) (hlam (k + N)) ht.1
      calc ‖a k‖ ^ 2 ≤ ((C₁ + C₂) * ‖⟪v (k + N), φ⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (C₁ + C₂) ^ 2 * ‖⟪v (k + N), φ⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have hb_bd : ∀ k : ℕ, ‖b k‖ ^ 2 ≤ (C₂ * T ^ α) ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := fun k ↦ by
      have h1 : ‖b k‖ ≤ (C₂ * T ^ α) * ‖⟪v (k + N), ψ⟫_ℂ‖ := by
        dsimp only [b]; rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc t ^ α * ‖Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ)
                (-((lam (k + N) * t ^ α : ℝ) : ℂ))‖
            ≤ T ^ α * C₂ := mul_le_mul (Real.rpow_le_rpow ht.1 ht.2 hα.1.le)
              (norm_mittagLeffler_neg_mul_rpow_le hα (α + 1) (hlam (k + N)) ht.1)
              (norm_nonneg _) (Real.rpow_nonneg hT _)
          _ = C₂ * T ^ α := mul_comm _ _
      calc ‖b k‖ ^ 2 ≤ ((C₂ * T ^ α) * ‖⟪v (k + N), ψ⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (C₂ * T ^ α) ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha_sum : Summable fun k ↦ ‖a k‖ ^ 2 :=
      (((summable_nat_add_iff N).2 hφ_sum).mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha_bd
    have hb_sum : Summable fun k ↦ ‖b k‖ ^ 2 :=
      (((summable_nat_add_iff N).2 hψ_sum).mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hb_bd
    have hc_sum : Summable fun k ↦ ‖c k‖ ^ 2 :=
      (tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam hα (add_pos hα.1 hβ.1) (α + β)
        (le_max_right M_f 0) hf_cont N (fun s hs ↦ by
          calc ∑' k : ℕ, ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2
              ≤ ∑' k : ℕ, ‖⟪v k, f s⟫_ℂ‖ ^ 2 :=
                tsum_tail_mono (v.summable_norm_sq_inner (f s)) (fun _ ↦ sq_nonneg _)
                  (Nat.zero_le N)
            _ = ‖f s‖ ^ 2 := v.tsum_norm_sq_inner (f s)
            _ ≤ (max M_f 0) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((hM_f s hs).trans (le_max_left _ _)) 2) ht).1
    have hc_sum_N₃ : Summable fun k ↦ ‖c0 (k + N₃)‖ ^ 2 :=
      (tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam hα (add_pos hα.1 hβ.1) (α + β)
        (le_max_right M_f 0) hf_cont N₃ (fun s hs ↦ by
          calc ∑' k : ℕ, ‖⟪v (k + N₃), f s⟫_ℂ‖ ^ 2
              ≤ ∑' k : ℕ, ‖⟪v k, f s⟫_ℂ‖ ^ 2 :=
                tsum_tail_mono (v.summable_norm_sq_inner (f s)) (fun _ ↦ sq_nonneg _)
                  (Nat.zero_le N₃)
            _ = ‖f s‖ ^ 2 := v.tsum_norm_sq_inner (f s)
            _ ≤ (max M_f 0) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((hM_f s hs).trans (le_max_left _ _)) 2) ht).1
    have ha_le : ∑' k : ℕ, ‖a k‖ ^ 2 < δ / 9 := by
      calc ∑' k : ℕ, ‖a k‖ ^ 2
          ≤ ∑' k : ℕ, (C₁ + C₂) ^ 2 * ‖⟪v (k + N), φ⟫_ℂ‖ ^ 2 :=
            ha_sum.tsum_le_tsum ha_bd (((summable_nat_add_iff N).2 hφ_sum).mul_left _)
        _ = (C₁ + C₂) ^ 2 * ∑' k : ℕ, ‖⟪v (k + N), φ⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ ≤ (C₁ + C₂) ^ 2 * ∑' k : ℕ, ‖⟪v (k + N₁), φ⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (tsum_tail_mono hφ_sum (fun _ ↦ sq_nonneg _) (le_max_left _ _)) (sq_nonneg _)
        _ ≤ (C₁ + C₂) ^ 2 * (δ / (9 * (C₁ + C₂) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hN₁ N₁ le_rfl).le (sq_nonneg _)
        _ < δ / 9 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hb_le : ∑' k : ℕ, ‖b k‖ ^ 2 < δ / 9 := by
      calc ∑' k : ℕ, ‖b k‖ ^ 2
          ≤ ∑' k : ℕ, (C₂ * T ^ α) ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 :=
            hb_sum.tsum_le_tsum hb_bd (((summable_nat_add_iff N).2 hψ_sum).mul_left _)
        _ = (C₂ * T ^ α) ^ 2 * ∑' k : ℕ, ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ ≤ (C₂ * T ^ α) ^ 2 * ∑' k : ℕ, ‖⟪v (k + N₂), ψ⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (tsum_tail_mono hψ_sum (fun _ ↦ sq_nonneg _)
                ((le_max_left _ _).trans (le_max_right _ _))) (sq_nonneg _)
        _ ≤ (C₂ * T ^ α) ^ 2 * (δ / (9 * (C₂ * T ^ α) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hN₂ N₂ le_rfl).le (sq_nonneg _)
        _ < δ / 9 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hc_le : ∑' k : ℕ, ‖c k‖ ^ 2 < δ / 9 :=
      (tsum_tail_mono ((summable_nat_add_iff (f := fun k ↦ ‖c0 k‖ ^ 2) N₃).1 hc_sum_N₃)
        (fun _ ↦ sq_nonneg _) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (hN₃ t ht)
    have hcongr : ∀ k : ℕ, Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), φ⟫_ℂ
        ⟪v (k + N), ψ⟫_ℂ (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t = a k + b k + c k := fun k ↦ by
      dsimp only [a, b, c, c0]; rw [Complex.scalarLangevinSol_def]; push_cast; ring
    obtain ⟨hsum_abc, hle_abc⟩ := tsum_norm_sq_add_add_le ha_sum hb_sum hc_sum
    refine ⟨hsum_abc.congr fun k ↦ by rw [hcongr k], ?_⟩
    simp_rw [hcongr]
    linarith
  exact ⟨N, fun t ht ↦ (summable_nat_add_iff N).1 (hmain t ht).1, fun t ht ↦ (hmain t ht).2⟩

/-- Square-summability of the modal coefficients of `hilbertLangevinSol` on `[0, T]`. -/
theorem summable_norm_sq_scalarLangevinSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (φ ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable fun k : ℕ ↦ ‖Complex.scalarLangevinSol α β (lam k) ⟪v k, φ⟫_ℂ
      ⟪v k, ψ⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ) t‖ ^ 2 := by
  obtain ⟨_, hsum, _⟩ :=
    summable_and_tsum_norm_sq_scalarLangevinSol_tail_lt v hlam hα hβ φ ψ hf_cont zero_lt_one
  exact hsum t ht

/-- Fourier-basis inner product of `hilbertLangevinSol`. -/
theorem inner_hilbertLangevinSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (φ ψ : H) {f : ℝ → H}
    (hf_cont : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    ⟪v k, hilbertLangevinSol v lam α β φ ψ f t⟫_ℂ =
      Complex.scalarLangevinSol α β (lam k) ⟪v k, φ⟫_ℂ ⟪v k, ψ⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ) t :=
  inner_eq_of_summable_norm_sq v
    (summable_norm_sq_scalarLangevinSol v hlam hα hβ φ ψ hf_cont ht) k

/-- Continuity of `hilbertLangevinSol` on `[0, T]`. -/
theorem continuousOn_hilbertLangevinSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (φ ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (hilbertLangevinSol v lam α β φ ψ f) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · rw [Icc_eq_empty (not_le.2 hT_neg)]; exact continuousOn_empty _
  refine HilbertBasis.continuousOn_tsum_of_tail_lt v
    (fun k ↦ Complex.continuousOn_scalarLangevinSol hα.1 hβ.1 hT _ _
      (((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf_cont))
    (fun t ht ↦ summable_norm_sq_scalarLangevinSol v hlam hα hβ φ ψ hf_cont ht)
    (fun δ hδ ↦ ?_)
  obtain ⟨N, _, hN⟩ :=
    summable_and_tsum_norm_sq_scalarLangevinSol_tail_lt v hlam hα hβ φ ψ hf_cont hδ
  exact ⟨N, hN⟩

private lemma summable_and_tsum_norm_sq_alphaDeriv_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ,
      (∀ t ∈ Icc 0 T, Summable fun k : ℕ ↦
        ‖⟪v k, ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam k * t ^ α : ℝ) : ℂ)) +
          ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
              ⟪v k, f η⟫_ℂ)‖ ^ 2) ∧
      (∀ t ∈ Icc 0 T, ∑' k : ℕ,
        ‖⟪v (k + N), ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam (k + N) * t ^ α : ℝ) : ℂ)) +
          ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
              ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 < δ) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact ⟨0, fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2)),
      fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))⟩
  let C₁ : ℝ := mlNegConst hα 1
  have hC₁ : 0 < C₁ := mlNegConst_pos hα 1
  have hψ_sum : Summable fun k : ℕ ↦ ‖⟪v k, ψ⟫_ℂ‖ ^ 2 := v.summable_norm_sq_inner ψ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tsum_tail_zero hψ_sum)).2 (δ / (4 * C₁ ^ 2 + 1)) (by positivity))
  obtain ⟨N₂, hN₂⟩ := exists_tsum_norm_rpow_mittagLeffler_integral_tail_lt v hlam hα hβ.1 β
    hf_cont (by positivity : 0 < δ / 4)
  let N : ℕ := max N₁ N₂
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hmain : ∀ t ∈ Icc 0 T,
      (Summable fun k : ℕ ↦
        ‖⟪v (k + N), ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam (k + N) * t ^ α : ℝ) : ℂ)) +
          ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
              ⟪v (k + N), f η⟫_ℂ)‖ ^ 2) ∧
      ∑' k : ℕ,
        ‖⟪v (k + N), ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam (k + N) * t ^ α : ℝ) : ℂ)) +
          ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
              ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 < δ := by
    intro t ht
    let a : ℕ → ℂ := fun k ↦
      ⟪v (k + N), ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam (k + N) * t ^ α : ℝ) : ℂ))
    let b0 : ℕ → ℂ := fun k ↦ ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v k, f η⟫_ℂ)
    let b : ℕ → ℂ := fun k ↦ b0 (k + N)
    have ha_bd : ∀ k : ℕ, ‖a k‖ ^ 2 ≤ C₁ ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := fun k ↦ by
      have h1 : ‖a k‖ ≤ C₁ * ‖⟪v (k + N), ψ⟫_ℂ‖ := by
        dsimp only [a]; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_mittagLeffler_neg_mul_rpow_le hα 1 (hlam (k + N)) ht.1) (norm_nonneg _)
      calc ‖a k‖ ^ 2 ≤ (C₁ * ‖⟪v (k + N), ψ⟫_ℂ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C₁ ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha_sum : Summable fun k ↦ ‖a k‖ ^ 2 :=
      (((summable_nat_add_iff N).2 hψ_sum).mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha_bd
    have hb_sum : Summable fun k ↦ ‖b k‖ ^ 2 :=
      (tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam hα hβ.1 β (le_max_right M_f 0)
        hf_cont N (fun s hs ↦ by
          calc ∑' k : ℕ, ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2
              ≤ ∑' k : ℕ, ‖⟪v k, f s⟫_ℂ‖ ^ 2 :=
                tsum_tail_mono (v.summable_norm_sq_inner (f s)) (fun _ ↦ sq_nonneg _)
                  (Nat.zero_le N)
            _ = ‖f s‖ ^ 2 := v.tsum_norm_sq_inner (f s)
            _ ≤ (max M_f 0) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((hM_f s hs).trans (le_max_left _ _)) 2) ht).1
    have hb_sum_N₂ : Summable fun k ↦ ‖b0 (k + N₂)‖ ^ 2 :=
      (tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam hα hβ.1 β (le_max_right M_f 0)
        hf_cont N₂ (fun s hs ↦ by
          calc ∑' k : ℕ, ‖⟪v (k + N₂), f s⟫_ℂ‖ ^ 2
              ≤ ∑' k : ℕ, ‖⟪v k, f s⟫_ℂ‖ ^ 2 :=
                tsum_tail_mono (v.summable_norm_sq_inner (f s)) (fun _ ↦ sq_nonneg _)
                  (Nat.zero_le N₂)
            _ = ‖f s‖ ^ 2 := v.tsum_norm_sq_inner (f s)
            _ ≤ (max M_f 0) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((hM_f s hs).trans (le_max_left _ _)) 2) ht).1
    have ha_le : ∑' k : ℕ, ‖a k‖ ^ 2 < δ / 4 := by
      calc ∑' k : ℕ, ‖a k‖ ^ 2
          ≤ ∑' k : ℕ, C₁ ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 :=
            ha_sum.tsum_le_tsum ha_bd (((summable_nat_add_iff N).2 hψ_sum).mul_left _)
        _ = C₁ ^ 2 * ∑' k : ℕ, ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ ≤ C₁ ^ 2 * ∑' k : ℕ, ‖⟪v (k + N₁), ψ⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (tsum_tail_mono hψ_sum (fun _ ↦ sq_nonneg _) (le_max_left _ _)) (sq_nonneg _)
        _ ≤ C₁ ^ 2 * (δ / (4 * C₁ ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hN₁ N₁ le_rfl).le (sq_nonneg _)
        _ < δ / 4 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hb_le : ∑' k : ℕ, ‖b k‖ ^ 2 < δ / 4 :=
      (tsum_tail_mono ((summable_nat_add_iff (f := fun k ↦ ‖b0 k‖ ^ 2) N₂).1 hb_sum_N₂)
        (fun _ ↦ sq_nonneg _) (le_max_right _ _)).trans_lt (hN₂ t ht)
    obtain ⟨hsum_ab, hle_ab⟩ := tsum_norm_sq_add_le ha_sum hb_sum
    refine ⟨hsum_ab, ?_⟩
    linarith
  exact ⟨N, fun t ht ↦ (summable_nat_add_iff N).1 (hmain t ht).1, fun t ht ↦ (hmain t ht).2⟩

/-- Fourier-basis inner product of `hilbertLangevinAlphaDeriv`. -/
theorem inner_hilbertLangevinAlphaDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (ψ : H) {f : ℝ → H}
    (hf_cont : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    ⟪v k, hilbertLangevinAlphaDeriv v lam α β ψ f t⟫_ℂ =
      ⟪v k, ψ⟫_ℂ * Complex.mittagLeffler (α : ℂ) 1 (-((lam k * t ^ α : ℝ) : ℂ)) +
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v k, f η⟫_ℂ) :=
  inner_eq_of_summable_norm_sq v
    ((summable_and_tsum_norm_sq_alphaDeriv_tail_lt v hlam hα hβ ψ hf_cont
      zero_lt_one).choose_spec.1 t ht) k

/-- Continuity of `hilbertLangevinAlphaDeriv` on `[0, T]`. -/
theorem continuousOn_hilbertLangevinAlphaDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (hilbertLangevinAlphaDeriv v lam α β ψ f) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · rw [Icc_eq_empty (not_le.2 hT_neg)]; exact continuousOn_empty _
  obtain ⟨_, hsum, _⟩ :=
    summable_and_tsum_norm_sq_alphaDeriv_tail_lt v hlam hα hβ ψ hf_cont zero_lt_one
  refine HilbertBasis.continuousOn_tsum_of_tail_lt v (fun k ↦ ?_) hsum (fun δ hδ ↦ ?_)
  · have hpow : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le
    have hml1 : Continuous (fun t : ℝ ↦
        Complex.mittagLeffler (α : ℂ) 1 (-((lam k * t ^ α : ℝ) : ℂ))) :=
      (Complex.differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp
        ((Complex.ofRealCLM.continuous.comp (continuous_const.mul hpow)).neg)
    have hpr : ContinuousOn (prabhakarIntegral α β (-lam k) 1 0
        (fun η ↦ ⟪v k, f η⟫_ℂ)) (Icc 0 T) :=
      continuousOn_prabhakarIntegral hα.1 hβ.1 hT
        (((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf_cont)
    refine (((continuous_const (y := ⟪v k, ψ⟫_ℂ)).mul hml1).continuousOn.add hpr).congr
      fun t ht ↦ ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [prabhakarIntegral_def, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
    simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_mittagLeffler, Complex.ofReal_neg, neg_mul]
    ring
  · obtain ⟨N, _, hN⟩ :=
      summable_and_tsum_norm_sq_alphaDeriv_tail_lt v hlam hα hβ ψ hf_cont hδ
    exact ⟨N, hN⟩

private lemma summable_and_tsum_norm_sq_lam_mul_scalarLangevinSol_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (φ : A.domain) (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ,
      (∀ t ∈ Icc 0 T, Summable fun k : ℕ ↦ ‖(lam k : ℂ) *
        Complex.scalarLangevinSol α β (lam k) ⟪v k, (φ : H)⟫_ℂ ⟪v k, ψ⟫_ℂ
          (fun η ↦ ⟪v k, f η⟫_ℂ) t‖ ^ 2) ∧
      (∀ t ∈ Icc 0 T, ∑' k : ℕ, ‖(lam (k + N) : ℂ) *
        Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), (φ : H)⟫_ℂ ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2 < δ) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact ⟨0, fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2)),
      fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))⟩
  let C₁ : ℝ := mlNegConst hα 1
  let C₂ : ℝ := mlNegConst hα (α + 1)
  have hC₁ : 0 < C₁ := mlNegConst_pos hα 1
  have hC₂ : 0 < C₂ := mlNegConst_pos hα (α + 1)
  have hφ_dom_sum : Summable fun k : ℕ ↦ (lam k) ^ 2 * ‖⟪v k, (φ : H)⟫_ℂ‖ ^ 2 :=
    (LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv φ).1 φ.2
  have hψ_sum : Summable fun k : ℕ ↦ ‖⟪v k, ψ⟫_ℂ‖ ^ 2 := v.summable_norm_sq_inner ψ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tsum_tail_zero hφ_dom_sum)).2
      (δ / (9 * (C₁ + C₂) ^ 2 + 1)) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tsum_tail_zero hψ_sum)).2
      (δ / (9 * C₂ ^ 2 + 1)) (by positivity))
  obtain ⟨N₃, hN₃⟩ := exists_tsum_norm_mul_duhamel_integral_tail_lt hA hA_nn v hv hlam
    hα hβ.1 hε hf_cont hf_dom hf_rpow_cont (by positivity : 0 < δ / 9)
  let N : ℕ := max N₁ (max N₂ N₃)
  let Φ : ℝ → H := fun s ↦ if hs : s ∈ Icc 0 T then A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0
  obtain ⟨M_Φ, hM_Φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_rpow_cont
  have hΦ_bd : ∀ (M₀ : ℕ) (s : ℝ), s ∈ Icc 0 T →
      ∑' k : ℕ, (lam (k + M₀)) ^ (2 * ε) * ‖⟪v (k + M₀), f s⟫_ℂ‖ ^ 2 ≤ (max M_Φ 0) ^ 2 := by
    intro M₀ s hs
    have hinner : ∀ k : ℕ, (lam (k + M₀)) ^ (2 * ε) * ‖⟪v (k + M₀), f s⟫_ℂ‖ ^ 2 =
        ‖⟪v (k + M₀), Φ s⟫_ℂ‖ ^ 2 := fun k ↦ by
      dsimp only [Φ]
      rw [dite_eq_left hs, LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε ⟨f s, hf_dom s hs⟩ (k + M₀), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hlam _).le _), mul_pow,
        ← Real.rpow_natCast ((lam (k + M₀)) ^ ε) 2, ← Real.rpow_mul (hlam _).le]
      congr 2; ring
    simp_rw [hinner]
    calc ∑' k : ℕ, ‖⟪v (k + M₀), Φ s⟫_ℂ‖ ^ 2
        ≤ ∑' k : ℕ, ‖⟪v k, Φ s⟫_ℂ‖ ^ 2 :=
          tsum_tail_mono (v.summable_norm_sq_inner (Φ s)) (fun _ ↦ sq_nonneg _) (Nat.zero_le M₀)
      _ = ‖Φ s‖ ^ 2 := v.tsum_norm_sq_inner (Φ s)
      _ ≤ (max M_Φ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hM_Φ s hs).trans (le_max_left _ _)) 2
  have hmain : ∀ t ∈ Icc 0 T,
      (Summable fun k : ℕ ↦ ‖(lam (k + N) : ℂ) *
        Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), (φ : H)⟫_ℂ ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2) ∧
      ∑' k : ℕ, ‖(lam (k + N) : ℂ) *
        Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), (φ : H)⟫_ℂ ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2 < δ := by
    intro t ht
    let a : ℕ → ℂ := fun k ↦ (lam (k + N) : ℂ) * (⟪v (k + N), (φ : H)⟫_ℂ *
      (Complex.mittagLeffler (α : ℂ) 1 (-((lam (k + N) * t ^ α : ℝ) : ℂ)) +
        ((lam (k + N) * t ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam (k + N) * t ^ α : ℝ) : ℂ))))
    let b : ℕ → ℂ := fun k ↦ (lam (k + N) : ℂ) * (⟪v (k + N), ψ⟫_ℂ * (((t ^ α : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam (k + N) * t ^ α : ℝ) : ℂ))))
    let c : ℕ → ℂ := fun k ↦ (lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t, ((t - η) ^ (α + β - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
        (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ)
    have ha_bd : ∀ k : ℕ,
        ‖a k‖ ^ 2 ≤ (C₁ + C₂) ^ 2 * ((lam (k + N)) ^ 2 * ‖⟪v (k + N), (φ : H)⟫_ℂ‖ ^ 2) := by
      intro k
      have h1 : ‖a k‖ ≤ (C₁ + C₂) * (lam (k + N) * ‖⟪v (k + N), (φ : H)⟫_ℂ‖) := by
        dsimp only [a]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam _).le]
        calc lam (k + N) * (‖⟪v (k + N), (φ : H)⟫_ℂ‖ * ‖_‖)
            ≤ lam (k + N) * (‖⟪v (k + N), (φ : H)⟫_ℂ‖ * (C₁ + C₂)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((norm_add_le _ _).trans (add_le_add
                  (norm_mittagLeffler_neg_mul_rpow_le hα 1 (hlam _).le ht.1) ?_))
                (norm_nonneg _)) (hlam _).le
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg (hlam _).le (Real.rpow_nonneg ht.1 _))]
              exact norm_lam_rpow_mul_mittagLeffler_neg_le hα (α + 1) (hlam _).le ht.1
          _ = (C₁ + C₂) * (lam (k + N) * ‖⟪v (k + N), (φ : H)⟫_ℂ‖) := by ring
      calc ‖a k‖ ^ 2 ≤ ((C₁ + C₂) * (lam (k + N) * ‖⟪v (k + N), (φ : H)⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (C₁ + C₂) ^ 2 * ((lam (k + N)) ^ 2 * ‖⟪v (k + N), (φ : H)⟫_ℂ‖ ^ 2) := by ring
    have hb_bd : ∀ k : ℕ, ‖b k‖ ^ 2 ≤ C₂ ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := fun k ↦ by
      have h1 : ‖b k‖ ≤ C₂ * ‖⟪v (k + N), ψ⟫_ℂ‖ := by
        dsimp only [b]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam _).le,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
        calc lam (k + N) * (‖⟪v (k + N), ψ⟫_ℂ‖ * (t ^ α * ‖_‖))
            = (lam (k + N) * t ^ α * ‖_‖) * ‖⟪v (k + N), ψ⟫_ℂ‖ := by ring
          _ ≤ C₂ * ‖⟪v (k + N), ψ⟫_ℂ‖ := mul_le_mul_of_nonneg_right
              (norm_lam_rpow_mul_mittagLeffler_neg_le hα (α + 1) (hlam _).le ht.1)
              (norm_nonneg _)
      calc ‖b k‖ ^ 2 ≤ (C₂ * ‖⟪v (k + N), ψ⟫_ℂ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C₂ ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha_sum : Summable fun k ↦ ‖a k‖ ^ 2 :=
      (((summable_nat_add_iff N).2 hφ_dom_sum).mul_left _).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) ha_bd
    have hb_sum : Summable fun k ↦ ‖b k‖ ^ 2 :=
      (((summable_nat_add_iff N).2 hψ_sum).mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hb_bd
    have hc_sum : Summable fun k ↦ ‖c k‖ ^ 2 :=
      (tsum_norm_mul_duhamel_integral_tail_le hA hA_nn v hv hlam hα hβ.1 hε (le_max_right _ _)
        hf_cont hf_dom N (hΦ_bd N) ht).1
    have hc_sum_N₃ :=
      (tsum_norm_mul_duhamel_integral_tail_le hA hA_nn v hv hlam hα hβ.1 hε (le_max_right _ _)
        hf_cont hf_dom N₃ (hΦ_bd N₃) ht).1
    have ha_le : ∑' k : ℕ, ‖a k‖ ^ 2 < δ / 9 := by
      calc ∑' k : ℕ, ‖a k‖ ^ 2
          ≤ ∑' k : ℕ, (C₁ + C₂) ^ 2 * ((lam (k + N)) ^ 2 * ‖⟪v (k + N), (φ : H)⟫_ℂ‖ ^ 2) :=
            ha_sum.tsum_le_tsum ha_bd (((summable_nat_add_iff N).2 hφ_dom_sum).mul_left _)
        _ = (C₁ + C₂) ^ 2 * ∑' k : ℕ, (lam (k + N)) ^ 2 * ‖⟪v (k + N), (φ : H)⟫_ℂ‖ ^ 2 :=
            tsum_mul_left
        _ ≤ (C₁ + C₂) ^ 2 * ∑' k : ℕ, (lam (k + N₁)) ^ 2 * ‖⟪v (k + N₁), (φ : H)⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (tsum_tail_mono hφ_dom_sum (fun _ ↦ by positivity) (le_max_left _ _)) (sq_nonneg _)
        _ ≤ (C₁ + C₂) ^ 2 * (δ / (9 * (C₁ + C₂) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hN₁ N₁ le_rfl).le (sq_nonneg _)
        _ < δ / 9 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hb_le : ∑' k : ℕ, ‖b k‖ ^ 2 < δ / 9 := by
      calc ∑' k : ℕ, ‖b k‖ ^ 2
          ≤ ∑' k : ℕ, C₂ ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 :=
            hb_sum.tsum_le_tsum hb_bd (((summable_nat_add_iff N).2 hψ_sum).mul_left _)
        _ = C₂ ^ 2 * ∑' k : ℕ, ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ ≤ C₂ ^ 2 * ∑' k : ℕ, ‖⟪v (k + N₂), ψ⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (tsum_tail_mono hψ_sum (fun _ ↦ sq_nonneg _)
                ((le_max_left _ _).trans (le_max_right _ _))) (sq_nonneg _)
        _ ≤ C₂ ^ 2 * (δ / (9 * C₂ ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hN₂ N₂ le_rfl).le (sq_nonneg _)
        _ < δ / 9 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hc_le : ∑' k : ℕ, ‖c k‖ ^ 2 < δ / 9 :=
      (tsum_tail_mono ((summable_nat_add_iff (f := fun k : ℕ ↦ ‖(lam k : ℂ) *
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (α + β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
            (-((lam k * (t - η) ^ α : ℝ) : ℂ)) * ⟪v k, f η⟫_ℂ)‖ ^ 2) N₃).1 hc_sum_N₃)
        (fun _ ↦ sq_nonneg _) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (hN₃ t ht)
    have hcongr : ∀ k : ℕ, (lam (k + N) : ℂ) *
        Complex.scalarLangevinSol α β (lam (k + N)) ⟪v (k + N), (φ : H)⟫_ℂ ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t = a k + b k + c k := fun k ↦ by
      dsimp only [a, b, c]; rw [Complex.scalarLangevinSol_def]; push_cast; ring
    obtain ⟨hsum_abc, hle_abc⟩ := tsum_norm_sq_add_add_le ha_sum hb_sum hc_sum
    refine ⟨hsum_abc.congr fun k ↦ by rw [hcongr k], ?_⟩
    simp_rw [hcongr]
    linarith
  exact ⟨N, fun t ht ↦ (summable_nat_add_iff N).1 (hmain t ht).1, fun t ht ↦ (hmain t ht).2⟩

/-- Domain membership `hilbertLangevinSol v lam α β φ ψ f t ∈ A.domain` for all `t ∈ [0, T]` when
`φ ∈ D(A)`, `ψ ∈ H`, `f ∈ C([0, T]; D(A^ε))`, and `λ_k > 0`. -/
theorem hilbertLangevinSol_mem_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (φ : A.domain) (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    hilbertLangevinSol v lam α β φ ψ f t ∈ A.domain := by
  obtain ⟨_, hsum_lam, _⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinSol_tail_lt hA hA_nn
    v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont zero_lt_one
  refine LinearPMap.mem_domain_of_tsum_hilbertBasis hA v hv rfl
    (summable_norm_sq_scalarLangevinSol v (fun k ↦ (hlam k).le) hα hβ φ ψ hf_cont ht) ?_
  refine (hsum_lam t ht).congr fun k ↦ ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hlam k).le]

/-- Termwise action of `A` on `hilbertLangevinSol` (Eq. (3.4)). -/
theorem apply_hilbertLangevinSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (φ : A.domain) (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu_dom : hilbertLangevinSol v lam α β φ ψ f t ∈ A.domain :=
      hilbertLangevinSol_mem_domain hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom
        hf_rpow_cont ht) :
    A ⟨hilbertLangevinSol v lam α β φ ψ f t, hu_dom⟩ =
      ∑' k : ℕ, ((lam k : ℂ) * Complex.scalarLangevinSol α β (lam k) ⟪v k, (φ : H)⟫_ℂ
        ⟪v k, ψ⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ) t) • v k := by
  obtain ⟨_, hsum_lam, _⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinSol_tail_lt hA hA_nn
    v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont zero_lt_one
  refine LinearPMap.apply_tsum_hilbertBasis hA v hv rfl
    (summable_norm_sq_scalarLangevinSol v (fun k ↦ (hlam k).le) hα hβ φ ψ hf_cont ht) ?_ hu_dom
  refine (hsum_lam t ht).congr fun k ↦ ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hlam k).le]

/-- Continuity of `t ↦ A ⟨hilbertLangevinSol v lam α β φ ψ f t, _⟩` on `[0, T]` (and hence on
`(0, T]`, Theorem 1.2). -/
theorem continuousOn_apply_hilbertLangevinSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (φ : A.domain) (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    (hu_dom : ∀ t ∈ Icc 0 T, hilbertLangevinSol v lam α β φ ψ f t ∈ A.domain :=
      fun _ ht ↦ hilbertLangevinSol_mem_domain hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom
        hf_rpow_cont ht) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 T then
      A ⟨hilbertLangevinSol v lam α β φ ψ f t, hu_dom t ht⟩ else 0) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact fun _ ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))
  obtain ⟨_, hsum_lam, _⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinSol_tail_lt hA hA_nn
    v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont zero_lt_one
  have hcont_tsum : ContinuousOn (fun t ↦ ∑' k : ℕ, ((lam k : ℂ) *
      Complex.scalarLangevinSol α β (lam k) ⟪v k, (φ : H)⟫_ℂ ⟪v k, ψ⟫_ℂ
        (fun η ↦ ⟪v k, f η⟫_ℂ) t) • v k) (Icc 0 T) := by
    refine HilbertBasis.continuousOn_tsum_of_tail_lt v (fun k ↦ ?_) hsum_lam (fun δ hδ ↦ ?_)
    · exact continuousOn_const.mul (Complex.continuousOn_scalarLangevinSol hα.1 hβ.1 hT _ _
        (((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf_cont))
    · obtain ⟨N, _, hN⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinSol_tail_lt hA hA_nn
        v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont hδ
      exact ⟨N, hN⟩
  refine hcont_tsum.congr fun t ht ↦ ?_
  rw [dite_eq_left ht, apply_hilbertLangevinSol hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom
    hf_rpow_cont ht (hu_dom t ht)]

private lemma hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral 1 0 g) (g t) t := by
  let gext : ℝ → E := fun s ↦ g (max 0 (min T s))
  have hgext : Continuous gext := hg.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le (ht.1.trans ht.2).le (min_le_left _ _)⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 t)
    hgext.aestronglyMeasurable.stronglyMeasurableAtFilter hgext.continuousAt
  have hgext_t : gext t = g t := by simp [gext, min_eq_right ht.2.le, max_eq_right ht.1.le]
  rw [hgext_t] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hs.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have huT : u ≤ T := le_trans hu.2.le hs.2.le
  dsimp only [gext]
  rw [min_eq_right huT, max_eq_right hu.1.le]

end ContinuityAndDomain

section RegularizedWellPosedness

/-- **Regularized Caputo Hilbert-space Langevin solution predicate** (Eq. (1.1),
Definition 1.1): `u ∈ C([0, T]; H)` with `u 0 = φ`, `u t ∈ A.domain` for all `t ∈ [0, T]`,
`A u ∈ C((0, T]; H)` with `I_{0^+}^{1 - β}(A u - A φ)` defined on `(0, T]`,
`g ∈ C([0, T]; H)` with `g 0 = ψ` representing the regularized Caputo derivative $D_t^\alpha u$,
and continuous regularized $\beta$-derivatives `dg, dAu ∈ C((0, T]; H)` such that
$\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1 - \alpha}(u - \varphi)(t) = g(t)$,
$\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1 - \beta}(g - \psi)(t) = dg(t)$, and
$\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1 - \beta}(A u - A \varphi)(t) = dAu(t)$ on $(0, T)$,
with $dg(t) + dAu(t) = f(t)$ on $(0, T]$. -/
def IsRegularizedHilbertLangevinSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (α β T : ℝ) (φ ψ : H) (f u : ℝ → H) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧
    ∃ (hφ_dom : φ ∈ A.domain) (hu_dom : ∀ t ∈ Icc 0 T, u t ∈ A.domain),
      ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0) (Ioc 0 T) ∧
      (∀ s ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0
        (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0) s) ∧
      ∃ g : ℝ → H, ContinuousOn g (Icc 0 T) ∧ g 0 = ψ ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - φ)) (g t) t) ∧
        ∃ dg dAu : ℝ → H, ContinuousOn dg (Ioc 0 T) ∧ ContinuousOn dAu (Ioc 0 T) ∧
          (∀ t ∈ Ioo 0 T,
            HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ)) (dg t) t) ∧
          (∀ t ∈ Ioo 0 T,
            HasDerivAt (riemannLiouvilleIntegral (1 - β) 0
              (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0))
              (dAu t) t) ∧
          (∀ t ∈ Ioc 0 T, dg t + dAu t = f t)

/-- Definitional equivalence unfolding `IsRegularizedHilbertLangevinSol` across modules. -/
theorem isRegularizedHilbertLangevinSol_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {α β T : ℝ} {φ ψ : H} {f u : ℝ → H} :
    IsRegularizedHilbertLangevinSol A α β T φ ψ f u ↔
      ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧
        ∃ (hφ_dom : φ ∈ A.domain) (hu_dom : ∀ t ∈ Icc 0 T, u t ∈ A.domain),
          ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0) (Ioc 0 T) ∧
          (∀ s ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0
            (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0) s) ∧
          ∃ g : ℝ → H, ContinuousOn g (Icc 0 T) ∧ g 0 = ψ ∧
            (∀ t ∈ Ioo 0 T,
              HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - φ)) (g t) t) ∧
            ∃ dg dAu : ℝ → H, ContinuousOn dg (Ioc 0 T) ∧ ContinuousOn dAu (Ioc 0 T) ∧
              (∀ t ∈ Ioo 0 T,
                HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ)) (dg t) t) ∧
              (∀ t ∈ Ioo 0 T,
                HasDerivAt (riemannLiouvilleIntegral (1 - β) 0
                  (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0))
                  (dAu t) t) ∧
              (∀ t ∈ Ioc 0 T, dg t + dAu t = f t) :=
  Iff.rfl

/-- **Regularized Caputo $\beta$-derivative series of $A u$**:
$dAu(t) = \sum_{k=0}^\infty \lambda_k \, dy_k(t)\, v_k$, where $dy_k$ is the regularized scalar
$\beta$-derivative `Complex.scalarLangevinBetaDeriv`. -/
@[expose] def hilbertLangevinApplyBetaDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α β : ℝ) (ψ : H)
    (f : ℝ → H) (t : ℝ) : H :=
  ∑' k : ℕ, ((lam k : ℂ) * Complex.scalarLangevinBetaDeriv α β (lam k) ⟪v k, ψ⟫_ℂ
    (fun η ↦ ⟪v k, f η⟫_ℂ) t) • v k

private lemma scalarLangevinBetaDeriv_eq_integral {α β lam : ℝ} (ψ_k : ℂ) (f_k : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    Complex.scalarLangevinBetaDeriv α β lam ψ_k f_k t =
      ψ_k * ((t ^ (α - β) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
      ∫ η in (0 : ℝ)..t, ((t - η) ^ (α - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) * f_k η) := by
  rw [Complex.scalarLangevinBetaDeriv_def, prabhakarIntegral_def]
  congr 1
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
  simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_mittagLeffler, Complex.ofReal_neg, neg_mul]
  ring

private lemma summable_and_tsum_norm_sq_lam_mul_scalarLangevinBetaDeriv_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε δ₀ T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (hδ₀ : 0 < δ₀) (_hδ₀T : δ₀ ≤ T) (ψ : H) {f : ℝ → H}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ N : ℕ,
      (∀ t ∈ Icc δ₀ T, Summable fun k : ℕ ↦ ‖(lam k : ℂ) *
        Complex.scalarLangevinBetaDeriv α β (lam k) ⟪v k, ψ⟫_ℂ
          (fun η ↦ ⟪v k, f η⟫_ℂ) t‖ ^ 2) ∧
      (∀ t ∈ Icc δ₀ T, ∑' k : ℕ, ‖(lam (k + N) : ℂ) *
        Complex.scalarLangevinBetaDeriv α β (lam (k + N)) ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2 < η₀) := by
  let C : ℝ := mlNegConst hα (α + 1 - β)
  have hC_pos : 0 < C := mlNegConst_pos hα (α + 1 - β)
  let K : ℝ := C * δ₀ ^ (-β)
  have hK_pos : 0 < K := mul_pos hC_pos (Real.rpow_pos_of_pos hδ₀ _)
  have hψ_sum : Summable fun k : ℕ ↦ ‖⟪v k, ψ⟫_ℂ‖ ^ 2 := v.summable_norm_sq_inner ψ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tsum_tail_zero hψ_sum)).2 (η₀ / (4 * K ^ 2 + 1)) (by positivity))
  obtain ⟨N₂, hN₂⟩ := exists_tsum_norm_mul_rpow_mittagLeffler_integral_tail_lt hA hA_nn v hv
    hlam hα hε α hf_cont hf_dom hf_rpow_cont (by positivity : 0 < η₀ / 4)
  let N : ℕ := max N₁ N₂
  let Φ : ℝ → H := fun s ↦ if hs : s ∈ Icc 0 T then A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0
  obtain ⟨M_Φ, hM_Φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_rpow_cont
  have hΦ_bd : ∀ (M₀ : ℕ) (s : ℝ), s ∈ Icc 0 T →
      ∑' k : ℕ, (lam (k + M₀)) ^ (2 * ε) * ‖⟪v (k + M₀), f s⟫_ℂ‖ ^ 2 ≤ (max M_Φ 0) ^ 2 := by
    intro M₀ s hs
    have hinner : ∀ k : ℕ, (lam (k + M₀)) ^ (2 * ε) * ‖⟪v (k + M₀), f s⟫_ℂ‖ ^ 2 =
        ‖⟪v (k + M₀), Φ s⟫_ℂ‖ ^ 2 := fun k ↦ by
      dsimp only [Φ]
      rw [dite_eq_left hs, LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε ⟨f s, hf_dom s hs⟩ (k + M₀), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hlam _).le _), mul_pow,
        ← Real.rpow_natCast ((lam (k + M₀)) ^ ε) 2, ← Real.rpow_mul (hlam _).le]
      congr 2; ring
    simp_rw [hinner]
    calc ∑' k : ℕ, ‖⟪v (k + M₀), Φ s⟫_ℂ‖ ^ 2
        ≤ ∑' k : ℕ, ‖⟪v k, Φ s⟫_ℂ‖ ^ 2 :=
          tsum_tail_mono (v.summable_norm_sq_inner (Φ s)) (fun _ ↦ sq_nonneg _) (Nat.zero_le M₀)
      _ = ‖Φ s‖ ^ 2 := v.tsum_norm_sq_inner (Φ s)
      _ ≤ (max M_Φ 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hM_Φ s hs).trans (le_max_left _ _)) 2
  have hmain : ∀ t ∈ Icc δ₀ T,
      (Summable fun k : ℕ ↦ ‖(lam (k + N) : ℂ) *
        Complex.scalarLangevinBetaDeriv α β (lam (k + N)) ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2) ∧
      ∑' k : ℕ, ‖(lam (k + N) : ℂ) *
        Complex.scalarLangevinBetaDeriv α β (lam (k + N)) ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t‖ ^ 2 < η₀ := by
    intro t ht
    have ht0T : t ∈ Icc 0 T := ⟨hδ₀.le.trans ht.1, ht.2⟩
    have ht_pos : 0 < t := hδ₀.trans_le ht.1
    let a : ℕ → ℂ := fun k ↦ (lam (k + N) : ℂ) * (⟪v (k + N), ψ⟫_ℂ * ((t ^ (α - β) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam (k + N) * t ^ α : ℝ) : ℂ)))
    let b : ℕ → ℂ := fun k ↦ (lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t, ((t - η) ^ (α - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v (k + N), f η⟫_ℂ)
    have ha_bd : ∀ k : ℕ, ‖a k‖ ^ 2 ≤ K ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := fun k ↦ by
      have h1 : ‖a k‖ ≤ K * ‖⟪v (k + N), ψ⟫_ℂ‖ := by
        dsimp only [a]
        have hpow_eq : lam (k + N) * t ^ (α - β) = (lam (k + N) * t ^ α) * t ^ (-β) := by
          rw [show α - β = α + (-β) by ring, Real.rpow_add ht_pos]; ring
        have hpow_neg : t ^ (-β) ≤ δ₀ ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hδ₀ ht.1 (by linarith [hβ.1])
        have hml_bd : lam (k + N) * t ^ α *
            ‖Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ)
              (-((lam (k + N) * t ^ α : ℝ) : ℂ))‖ ≤ C :=
          norm_lam_rpow_mul_mittagLeffler_neg_le hα (α + 1 - β) (hlam _).le ht_pos.le
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam _).le,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
        calc lam (k + N) * (‖⟪v (k + N), ψ⟫_ℂ‖ * t ^ (α - β) *
              ‖Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ)
                (-((lam (k + N) * t ^ α : ℝ) : ℂ))‖)
            = (lam (k + N) * t ^ (α - β)) *
                ‖Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ)
                  (-((lam (k + N) * t ^ α : ℝ) : ℂ))‖ * ‖⟪v (k + N), ψ⟫_ℂ‖ := by ring
          _ = (lam (k + N) * t ^ α *
                ‖Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ)
                  (-((lam (k + N) * t ^ α : ℝ) : ℂ))‖) * t ^ (-β) * ‖⟪v (k + N), ψ⟫_ℂ‖ := by
              rw [hpow_eq]; ring
          _ ≤ C * δ₀ ^ (-β) * ‖⟪v (k + N), ψ⟫_ℂ‖ := by
              gcongr
          _ = K * ‖⟪v (k + N), ψ⟫_ℂ‖ := rfl
      calc ‖a k‖ ^ 2 ≤ (K * ‖⟪v (k + N), ψ⟫_ℂ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = K ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha_sum : Summable fun k ↦ ‖a k‖ ^ 2 :=
      (((summable_nat_add_iff N).2 hψ_sum).mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha_bd
    have ha_le : ∑' k : ℕ, ‖a k‖ ^ 2 < η₀ / 4 := by
      calc ∑' k : ℕ, ‖a k‖ ^ 2
          ≤ ∑' k : ℕ, K ^ 2 * ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 :=
            ha_sum.tsum_le_tsum ha_bd (((summable_nat_add_iff N).2 hψ_sum).mul_left _)
        _ = K ^ 2 * ∑' k : ℕ, ‖⟪v (k + N), ψ⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ ≤ K ^ 2 * ∑' k : ℕ, ‖⟪v (k + N₁), ψ⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (tsum_tail_mono hψ_sum (fun _ ↦ sq_nonneg _) (le_max_left _ _)) (sq_nonneg _)
        _ ≤ K ^ 2 * (η₀ / (4 * K ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hN₁ N₁ le_rfl).le (sq_nonneg _)
        _ < η₀ / 4 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hb_sum : Summable fun k ↦ ‖b k‖ ^ 2 :=
      (tsum_norm_mul_rpow_mittagLeffler_integral_tail_le hA hA_nn v hv hlam hα hε α
        (le_max_right M_Φ 0) hf_cont hf_dom N (hΦ_bd N) ht0T).1
    have hb_sum_N₂ := (tsum_norm_mul_rpow_mittagLeffler_integral_tail_le hA hA_nn v hv hlam hα hε α
      (le_max_right M_Φ 0) hf_cont hf_dom N₂ (hΦ_bd N₂) ht0T).1
    have hb_le : ∑' k : ℕ, ‖b k‖ ^ 2 < η₀ / 4 :=
      (tsum_tail_mono ((summable_nat_add_iff (f := fun k : ℕ ↦ ‖(lam k : ℂ) *
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (α - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v k, f η⟫_ℂ)‖ ^ 2) N₂).1 hb_sum_N₂) (fun _ ↦ sq_nonneg _)
        (le_max_right _ _)).trans_lt (hN₂ t ht0T)
    have hcongr : ∀ k : ℕ, (lam (k + N) : ℂ) *
        Complex.scalarLangevinBetaDeriv α β (lam (k + N)) ⟪v (k + N), ψ⟫_ℂ
          (fun η ↦ ⟪v (k + N), f η⟫_ℂ) t = a k + b k := fun k ↦ by
      dsimp only [a, b]
      rw [scalarLangevinBetaDeriv_eq_integral _ _ ht_pos.le, mul_add]
    obtain ⟨hsum_ab, hle_ab⟩ := tsum_norm_sq_add_le ha_sum hb_sum
    refine ⟨hsum_ab.congr fun k ↦ by rw [hcongr k], ?_⟩
    simp_rw [hcongr]
    linarith
  exact ⟨N, fun t ht ↦ (summable_nat_add_iff N).1 (hmain t ht).1, fun t ht ↦ (hmain t ht).2⟩

private lemma inner_hilbertLangevinApplyBetaDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (k : ℕ) :
    ⟪v k, hilbertLangevinApplyBetaDeriv v lam α β ψ f t⟫_ℂ =
      (lam k : ℂ) * Complex.scalarLangevinBetaDeriv α β (lam k) ⟪v k, ψ⟫_ℂ
        (fun η ↦ ⟪v k, f η⟫_ℂ) t := by
  obtain ⟨_, hsum, _⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinBetaDeriv_tail_lt
    hA hA_nn v hv hlam hα hβ hε ht.1 ht.2 ψ hf_cont hf_dom hf_rpow_cont zero_lt_one
  exact inner_eq_of_summable_norm_sq v (hsum t ⟨le_rfl, ht.2⟩) k

/-- Continuity of the regularized Caputo $\beta$-derivative series `hilbertLangevinApplyBetaDeriv`
on `(0, T]`. -/
theorem continuousOn_hilbertLangevinApplyBetaDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (ψ : H) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T)) :
    ContinuousOn (hilbertLangevinApplyBetaDeriv v lam α β ψ f) (Ioc 0 T) := by
  intro t ht
  let δ₀ : ℝ := t / 2
  have hδ₀ : 0 < δ₀ := half_pos ht.1
  have hδ₀T : δ₀ ≤ T := (half_lt_self ht.1).le.trans ht.2
  obtain ⟨_, hsum, _⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinBetaDeriv_tail_lt
    hA hA_nn v hv hlam hα hβ hε hδ₀ hδ₀T ψ hf_cont hf_dom hf_rpow_cont zero_lt_one
  have hT_nn : 0 ≤ T := ht.1.le.trans ht.2
  have hcont_Icc : ContinuousOn (hilbertLangevinApplyBetaDeriv v lam α β ψ f) (Icc δ₀ T) := by
    refine HilbertBasis.continuousOn_tsum_of_tail_lt v (fun k ↦ ?_) hsum (fun η hη ↦ ?_)
    · exact continuousOn_const.mul ((Complex.continuousOn_scalarLangevinBetaDeriv hα.1 hT_nn
        ⟪v k, ψ⟫_ℂ (((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn
          hf_cont)).mono fun _ hs ↦ ⟨hδ₀.trans_le hs.1, hs.2⟩)
    · obtain ⟨N, _, hN⟩ := summable_and_tsum_norm_sq_lam_mul_scalarLangevinBetaDeriv_tail_lt
        hA hA_nn v hv hlam hα hβ hε hδ₀ hδ₀T ψ hf_cont hf_dom hf_rpow_cont hη
      exact ⟨N, hN⟩
  refine (hcont_Icc.continuousWithinAt ⟨(half_lt_self ht.1).le, ht.2⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Ioi δ₀, isOpen_Ioi, half_lt_self ht.1, fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩⟩

/-- **Existence for the regularized Hilbert-space Langevin Cauchy problem** (Theorem 1.2):
for `0 < α, β < 1`, `0 < ε < 1`, `T > 0`, `φ ∈ D(A)`, `ψ ∈ H`, and `f ∈ C([0, T]; D(A^ε))`,
`hilbertLangevinSol v lam α β φ ψ f` satisfies `IsRegularizedHilbertLangevinSol`. -/
theorem hilbertLangevinSol_isRegularizedHilbertLangevinSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (hT : 0 < T) (φ : A.domain) (ψ : H) {f : ℝ → H}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T)) :
    IsRegularizedHilbertLangevinSol A α β T φ ψ f
      (hilbertLangevinSol v lam α β φ ψ f) := by
  let u := hilbertLangevinSol v lam α β φ ψ f
  let g := hilbertLangevinAlphaDeriv v lam α β ψ f
  let dAu := hilbertLangevinApplyBetaDeriv v lam α β ψ f
  let dg : ℝ → H := fun t ↦ f t - dAu t
  have hlam_nn : ∀ k : ℕ, 0 ≤ lam k := fun k ↦ (hlam k).le
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    continuousOn_hilbertLangevinSol v hlam_nn hα hβ φ ψ hf_cont
  have hu0 : u 0 = φ := hilbertLangevinSol_zero v lam hα.1.ne' β φ ψ f
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuousOn_hilbertLangevinAlphaDeriv v hlam_nn hα hβ ψ hf_cont
  have hg0 : g 0 = ψ := hilbertLangevinAlphaDeriv_zero v lam hα.1.ne' β ψ f
  have hu_dom : ∀ t ∈ Icc 0 T, u t ∈ A.domain := fun _ ht ↦
    hilbertLangevinSol_mem_domain hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont ht
  let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0
  have hAu_cont_Icc : ContinuousOn Au (Icc 0 T) :=
    continuousOn_apply_hilbertLangevinSol hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom
      hf_rpow_cont hu_dom
  have hAu_RL : ∀ s ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0
      (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0) s := by
    intro s hs
    have hcongr : EqOn (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0)
        (fun r ↦ Au r - A φ) (Icc 0 s) := fun r hr ↦ by
      have hrT : r ∈ Icc 0 T := Icc_subset_Icc_right hs.2 hr
      dsimp only [Au]; rw [dite_eq_left hrT, dite_eq_left hrT]
    exact (ContinuousOn.congr ((hAu_cont_Icc.sub continuousOn_const).mono
      (Icc_subset_Icc_right hs.2)) hcongr).riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
  have hdAu_cont : ContinuousOn dAu (Ioc 0 T) :=
    continuousOn_hilbertLangevinApplyBetaDeriv hA hA_nn v hv hlam hα hβ hε ψ hf_cont hf_dom
      hf_rpow_cont
  have hdg_cont : ContinuousOn dg (Ioc 0 T) :=
    (hf_cont.mono Ioc_subset_Icc_self).sub hdAu_cont
  have hinner_gk : ∀ (k : ℕ) {r : ℝ}, r ∈ Icc 0 T →
      ⟪v k, g r⟫_ℂ = Complex.scalarLangevinAlphaDeriv α β (lam k) ⟪v k, ψ⟫_ℂ
        (fun η ↦ ⟪v k, f η⟫_ℂ) r := fun k {r} hr ↦ by
    rw [inner_hilbertLangevinAlphaDeriv v hlam_nn hα hβ ψ hf_cont hr k,
      Complex.scalarLangevinAlphaDeriv_def, prabhakarIntegral_def]
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · congr 1
      rw [intervalIntegral.integral_of_le hr_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_mittagLeffler, Complex.ofReal_neg, neg_mul]
      ring
  have hgk_cont : ∀ k : ℕ, ContinuousOn (Complex.scalarLangevinAlphaDeriv α β (lam k) ⟪v k, ψ⟫_ℂ
      (fun η ↦ ⟪v k, f η⟫_ℂ)) (Icc 0 T) := fun k ↦
    (((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hg_cont).congr
      fun _ hr ↦ (hinner_gk k hr).symm
  have hdAu_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (riemannLiouvilleIntegral (1 - β) 0
        (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0))
        (dAu t) t := by
    intro t ht
    let δ₀ : ℝ := t / 2
    have hδ₀ : 0 < δ₀ := half_pos ht.1
    have hδ₀_lt : δ₀ < t := half_lt_self ht.1
    have hδ₀T : δ₀ < T := lt_trans hδ₀_lt ht.2
    let F : ℝ → H := riemannLiouvilleIntegral (1 - β) 0
      (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0)
    have hdAu_Icc : ContinuousOn dAu (Icc δ₀ T) :=
      hdAu_cont.mono (fun _ hr ↦ ⟨hδ₀.trans_le hr.1, hr.2⟩)
    have hdAu_int : IntervalIntegrable dAu volume δ₀ T :=
      hdAu_Icc.intervalIntegrable_of_Icc hδ₀T.le
    have hd_right : HasDerivAt (fun s ↦ F δ₀ + ∫ r in δ₀..s, dAu r) (dAu t) t := by
      have ht_nhds : Icc δ₀ T ∈ 𝓝 t := Icc_mem_nhds hδ₀_lt ht.2
      have hdAu_δt : IntervalIntegrable dAu volume δ₀ t := by
        refine hdAu_int.mono_set ?_
        rw [uIcc_of_le hδ₀_lt.le, uIcc_of_le hδ₀T.le]
        exact Icc_subset_Icc_right ht.2.le
      have hd_int := intervalIntegral.integral_hasDerivAt_right hdAu_δt
        ((hdAu_cont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hdAu_Icc.continuousAt ht_nhds)
      simpa using hd_int.const_add (F δ₀)
    refine hd_right.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hδ₀_lt ht.2] with s hs
    have hs_pos : 0 < s := hδ₀.trans hs.1
    refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [v.repr_apply_apply, v.repr_apply_apply, inner_add_right]
    let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
    have hL_int : IntervalIntegrable (fun r ↦ ⟪v k, dAu r⟫_ℂ) volume δ₀ s :=
      (L.continuous.comp_continuousOn
        (hdAu_Icc.mono (Icc_subset_Icc_right hs.2.le))).intervalIntegrable_of_Icc hs.1.le
    have hL_comm : ⟪v k, ∫ r in δ₀..s, dAu r⟫_ℂ = ∫ r in δ₀..s, ⟪v k, dAu r⟫_ℂ := by
      simpa [L] using (L.intervalIntegral_comp_comm (hdAu_int.mono_set (by
        rw [uIcc_of_le hs.1.le, uIcc_of_le hδ₀T.le]; exact Icc_subset_Icc_right hs.2.le))).symm
    have hFk : ∀ r ∈ Icc δ₀ s, ⟪v k, F r⟫_ℂ = (lam k : ℂ) *
        riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ ⟪v k, u τ - φ⟫_ℂ) r := by
      intro r hr
      have hr_ioc : r ∈ Ioc 0 T := ⟨hδ₀.trans_le hr.1, hr.2.trans hs.2.le⟩
      have hRL := hAu_RL r hr_ioc
      dsimp only [F]
      rw [MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL k,
        riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hr_ioc.2⟩
      rw [dite_eq_left hτT, Complex.real_smul, Complex.real_smul, inner_sub_right, inner_sub_right,
        LinearPMap.inner_eigenbasis_apply_of_hilbertBasis hA v hv ⟨u τ, hu_dom τ hτT⟩ k,
        LinearPMap.inner_eigenbasis_apply_of_hilbertBasis hA v hv φ k]
      ring
    have hfk_cont : ContinuousOn (fun η ↦ ⟪v k, f η⟫_ℂ) (Icc 0 T) :=
      L.continuous.comp_continuousOn hf_cont
    have hk_deriv : ∀ r ∈ Ioo δ₀ s, HasDerivAt
        (fun τ ↦ (lam k : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun ω ↦ ⟪v k, u ω - φ⟫_ℂ) τ)
        ⟪v k, dAu r⟫_ℂ r := by
      intro r hr
      have hr_ioo : r ∈ Ioo 0 T := ⟨hδ₀.trans hr.1, hr.2.trans hs.2⟩
      have hr_ioc : r ∈ Ioc 0 T := ⟨hr_ioo.1, hr_ioo.2.le⟩
      rw [inner_hilbertLangevinApplyBetaDeriv hA hA_nn v hv hlam hα hβ hε ψ hf_cont hf_dom
        hf_rpow_cont hr_ioc k]
      have hsc_deriv := Complex.hasDerivAt_riemannLiouvilleIntegral_scalarLangevinSol
        (lam := lam k) hα hβ hT ⟪v k, (φ : H)⟫_ℂ ⟪v k, ψ⟫_ℂ hfk_cont hr_ioo
      have hev_k : riemannLiouvilleIntegral (1 - β) 0 (fun ω ↦ ⟪v k, u ω - φ⟫_ℂ) =ᶠ[𝓝 r]
          riemannLiouvilleIntegral (1 - β) 0 (fun ω ↦
            Complex.scalarLangevinSol α β (lam k) ⟪v k, (φ : H)⟫_ℂ ⟪v k, ψ⟫_ℂ
              (fun η ↦ ⟪v k, f η⟫_ℂ) ω - ⟪v k, (φ : H)⟫_ℂ) := by
        filter_upwards [Ioo_mem_nhds hr_ioo.1 hr_ioo.2] with ω hω
        refine riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hω.2.le⟩
        rw [inner_sub_right, inner_hilbertLangevinSol v hlam_nn hα hβ φ ψ hf_cont hτT k]
      exact (hsc_deriv.congr_of_eventuallyEq hev_k).const_mul (lam k : ℂ)
    have hcont_k : ContinuousOn
        (fun τ ↦ (lam k : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun ω ↦ ⟪v k, u ω - φ⟫_ℂ) τ)
        (Icc δ₀ s) :=
      (continuousOn_const.mul ((continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hβ.2)
        hT.le (L.continuous.comp_continuousOn
          (hu_cont.sub (continuousOn_const (c := (φ : H)))))).congr
        fun _ _ ↦ rfl)).mono fun _ hτ ↦ ⟨hδ₀.le.trans hτ.1, hτ.2.trans hs.2.le⟩
    have hftc_k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1 hk_deriv hL_int
      ((hcont_k.continuousWithinAt ⟨le_rfl, hs.1.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
          ⟨Iio s, isOpen_Iio, hs.1, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)))
      ((hcont_k.continuousWithinAt ⟨hs.1.le, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
          ⟨Ioi δ₀, isOpen_Ioi, hs.1, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩⟩)))
    rw [hL_comm, hftc_k, ← hFk s ⟨hs.1.le, le_rfl⟩, ← hFk δ₀ ⟨le_rfl, hs.1.le⟩]
    ring
  refine ⟨hu_cont, hu0, φ.2, hu_dom, hAu_cont_Icc.mono Ioc_subset_Icc_self, hAu_RL,
    g, hg_cont, hg0, ?_, dg, dAu, hdg_cont, hdAu_cont, ?_, hdAu_deriv, fun t _ ↦ sub_add_cancel _ _⟩
  · intro t ht
    have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - φ) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral 1 0 g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hRL1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun r ↦ u r - φ) s :=
        ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα.2)
          ((hu_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hs.2.le))
      have hRL2 : RiemannLiouvilleIntegrable 1 0 g s :=
        ContinuousOn.riemannLiouvilleIntegrable zero_lt_one
          (hg_cont.mono (Icc_subset_Icc_right hs.2.le))
      refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
      rw [v.repr_apply_apply, v.repr_apply_apply,
        MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL1 k,
        MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL2 k]
      have hfk_cont : ContinuousOn (fun η ↦ ⟪v k, f η⟫_ℂ) (Icc 0 T) :=
        ((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf_cont
      have hcongr1 : riemannLiouvilleIntegral (1 - α) 0 (fun r ↦ ⟪v k, u r - φ⟫_ℂ) s =
          riemannLiouvilleIntegral (1 - α) 0
            (riemannLiouvilleIntegral α 0 (Complex.scalarLangevinAlphaDeriv α β (lam k)
              ⟪v k, ψ⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ))) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦ by
          have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2.le⟩
          rw [inner_sub_right, inner_hilbertLangevinSol v hlam_nn hα hβ φ ψ hf_cont hrT k,
            Complex.scalarLangevinSol_sub_eq_riemannLiouvilleIntegral hα hβ hT
              ⟪v k, (φ : H)⟫_ℂ ⟪v k, ψ⟫_ℂ hfk_cont hrT]
      have hcongr2 : riemannLiouvilleIntegral 1 0 (fun r ↦ ⟪v k, g r⟫_ℂ) s =
          riemannLiouvilleIntegral 1 0
            (Complex.scalarLangevinAlphaDeriv α β (lam k) ⟪v k, ψ⟫_ℂ
              (fun η ↦ ⟪v k, f η⟫_ℂ)) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦
          hinner_gk k ⟨hr.1.le, hr.2.le.trans hs.2.le⟩
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα.2) hα.1
        (hgk_cont k) (Ioo_subset_Icc_self hs)
      rw [sub_add_cancel] at hsemi
      rw [hcongr1, hcongr2, hsemi]
    exact (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hg_cont ht).congr_of_eventuallyEq
      hev
  · intro t ht
    have hev : (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ) s +
          riemannLiouvilleIntegral (1 - β) 0
            (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0) s) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral 1 0 f := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hRL1 : RiemannLiouvilleIntegrable (1 - β) 0 (fun r ↦ g r - ψ) s :=
        ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
          ((hg_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hs.2.le))
      have hRL2 := hAu_RL s ⟨hs.1, hs.2.le⟩
      have hRL3 : RiemannLiouvilleIntegrable 1 0 f s :=
        ContinuousOn.riemannLiouvilleIntegrable zero_lt_one
          (hf_cont.mono (Icc_subset_Icc_right hs.2.le))
      refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
      rw [v.repr_apply_apply, v.repr_apply_apply, inner_add_right,
        MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL1 k,
        MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL2 k,
        MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL3 k]
      have hfk_cont : ContinuousOn (fun η ↦ ⟪v k, f η⟫_ℂ) (Icc 0 T) :=
        ((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf_cont
      have hRL1_c : RiemannLiouvilleIntegrable (1 - β) 0 (fun r ↦ ⟪v k, g r - ψ⟫_ℂ) s :=
        (((innerSL ℂ (v k)).restrictScalars ℝ).integrable_comp hRL1).congr
          (Eventually.of_forall fun r ↦ ContinuousLinearMap.map_smul _ _ _)
      have hRL2_c : RiemannLiouvilleIntegrable (1 - β) 0
          (fun r ↦ ⟪v k, if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0⟫_ℂ) s :=
        (((innerSL ℂ (v k)).restrictScalars ℝ).integrable_comp hRL2).congr
          (Eventually.of_forall fun r ↦ ContinuousLinearMap.map_smul _ _ _)
      rw [← riemannLiouvilleIntegral_add hRL1_c hRL2_c]
      have hcongr : riemannLiouvilleIntegral (1 - β) 0
          ((fun r ↦ ⟪v k, g r - ψ⟫_ℂ) +
            fun r ↦ ⟪v k, if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A φ else 0⟫_ℂ) s =
          riemannLiouvilleIntegral (1 - β) 0 (riemannLiouvilleIntegral β 0
            (fun η ↦ ⟪v k, f η⟫_ℂ)) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦ by
          have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2.le⟩
          dsimp only [Pi.add_apply]
          rw [dite_eq_left hrT, inner_sub_right, inner_sub_right,
            LinearPMap.inner_eigenbasis_apply_of_hilbertBasis hA v hv ⟨u r, hu_dom r hrT⟩ k,
            LinearPMap.inner_eigenbasis_apply_of_hilbertBasis hA v hv φ k,
            hinner_gk k hrT, inner_hilbertLangevinSol v hlam_nn hα hβ φ ψ hf_cont hrT k]
          have hsub_eq := @Complex.scalarLangevinAlphaDeriv_sub_add_mul_sol_sub α β (lam k) T hα hβ
            ⟪v k, (φ : H)⟫_ℂ ⟪v k, ψ⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ) hfk_cont r hrT
          rw [← mul_sub]
          linear_combination hsub_eq
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hβ.2) hβ.1
        hfk_cont (Ioo_subset_Icc_self hs)
      rw [sub_add_cancel] at hsemi
      rw [hcongr, hsemi]
    have hdsum := (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hf_cont
      ht).congr_of_eventuallyEq hev
    exact (hdsum.sub (hdAu_deriv t ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (add_sub_cancel_right _ _).symm)

/-- **Uniqueness for regularized Hilbert-space Langevin solutions** (Theorem 1.2):
any `IsRegularizedHilbertLangevinSol` equals `hilbertLangevinSol v lam α β φ ψ f` on `[0, T]`. -/
theorem eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T)
    {φ ψ : H} {f u : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hu : IsRegularizedHilbertLangevinSol A α β T φ ψ f u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = hilbertLangevinSol v lam α β φ ψ f t := by
  obtain ⟨hu_cont, hu0, hφ_dom, hu_dom, _, hAu_RL, g, hg_cont, _, hdα,
    dg, dAu, _, _, hdg, hdAu, heq⟩ := hu
  have hdβ : ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ g τ - ψ) s +
        riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ if hτ : τ ∈ Icc 0 T then
          A ⟨u τ, hu_dom τ hτ⟩ - A ⟨φ, hφ_dom⟩ else 0) s) (f r) r := by
    intro r hr
    have hsum := (hdg r hr).add (hdAu r hr)
    rwa [heq r ⟨hr.1, hr.2.le⟩] at hsum
  refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [v.repr_apply_apply, v.repr_apply_apply,
    inner_hilbertLangevinSol v hlam hα hβ φ ψ hf_cont ht k]
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  refine Complex.eq_scalarLangevinSol_of_regularized_sum hα hβ hT (φ := ⟪v k, φ⟫_ℂ)
    (ψ := ⟪v k, ψ⟫_ℂ) (L.continuous.comp_continuousOn hf_cont)
    (L.continuous.comp_continuousOn hu_cont)
    (by change L (u 0) = ⟪v k, φ⟫_ℂ; rw [hu0]; rfl) (L.continuous.comp_continuousOn hg_cont)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) ht
  · have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ ⟪v k, u s⟫_ℂ - ⟪v k, φ⟫_ℂ) =ᶠ[𝓝 r]
        L ∘ riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - φ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hRL : RiemannLiouvilleIntegrable (1 - α) 0 (fun τ ↦ u τ - φ) s :=
        ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα.2)
          ((hu_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hs.2.le))
      change riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ ⟪v k, u s⟫_ℂ - ⟪v k, φ⟫_ℂ) s =
        ⟪v k, riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - φ) s⟫_ℂ
      rw [MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL k]
      exact riemannLiouvilleIntegral_congr fun τ _ ↦ (inner_sub_right _ _ _).symm
    exact (L.hasFDerivAt.comp_hasDerivAt r (hdα r hr)).congr_of_eventuallyEq hev
  · have hev : (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ ⟪v k, g τ⟫_ℂ - ⟪v k, ψ⟫_ℂ) s +
          (lam k : ℂ) * riemannLiouvilleIntegral (1 - β) 0
            (fun τ ↦ ⟪v k, u τ⟫_ℂ - ⟪v k, φ⟫_ℂ) s) =ᶠ[𝓝 r]
        L ∘ fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ g τ - ψ) s +
          riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ if hτ : τ ∈ Icc 0 T then
            A ⟨u τ, hu_dom τ hτ⟩ - A ⟨φ, hφ_dom⟩ else 0) s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hRL1 : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ ↦ g τ - ψ) s :=
        ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
          ((hg_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hs.2.le))
      have hRL2 : RiemannLiouvilleIntegrable (1 - β) 0
          (fun τ ↦ if hτ : τ ∈ Icc 0 T then A ⟨u τ, hu_dom τ hτ⟩ - A ⟨φ, hφ_dom⟩ else 0) s :=
        hAu_RL s ⟨hs.1, hs.2.le⟩
      change riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ ⟪v k, g τ⟫_ℂ - ⟪v k, ψ⟫_ℂ) s +
          (lam k : ℂ) * riemannLiouvilleIntegral (1 - β) 0
            (fun τ ↦ ⟪v k, u τ⟫_ℂ - ⟪v k, φ⟫_ℂ) s =
        ⟪v k, riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ g τ - ψ) s +
          riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ if hτ : τ ∈ Icc 0 T then
            A ⟨u τ, hu_dom τ hτ⟩ - A ⟨φ, hφ_dom⟩ else 0) s⟫_ℂ
      rw [inner_add_right, MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL1 k,
        MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral v hRL2 k]
      have hterm1 : riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ ⟪v k, g τ⟫_ℂ - ⟪v k, ψ⟫_ℂ) s =
          riemannLiouvilleIntegral (1 - β) 0 (fun τ ↦ ⟪v k, g τ - ψ⟫_ℂ) s :=
        riemannLiouvilleIntegral_congr fun τ _ ↦ (inner_sub_right _ _ _).symm
      have hterm2 : (lam k : ℂ) * riemannLiouvilleIntegral (1 - β) 0
            (fun τ ↦ ⟪v k, u τ⟫_ℂ - ⟪v k, φ⟫_ℂ) s =
          riemannLiouvilleIntegral (1 - β) 0
            (fun τ ↦ ⟪v k, if hτ : τ ∈ Icc 0 T then
              A ⟨u τ, hu_dom τ hτ⟩ - A ⟨φ, hφ_dom⟩ else 0⟫_ℂ) s := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hs.2.le⟩
        rw [Complex.real_smul, Complex.real_smul, dite_eq_left hτT, inner_sub_right,
          LinearPMap.inner_eigenbasis_apply_of_hilbertBasis hA v hv ⟨u τ, hu_dom τ hτT⟩ k,
          LinearPMap.inner_eigenbasis_apply_of_hilbertBasis hA v hv ⟨φ, hφ_dom⟩ k]
        ring
      rw [hterm1, hterm2]
    exact (L.hasFDerivAt.comp_hasDerivAt r (hdβ r hr)).congr_of_eventuallyEq hev

end RegularizedWellPosedness

end

end Papers.arxiv_2505_08252
