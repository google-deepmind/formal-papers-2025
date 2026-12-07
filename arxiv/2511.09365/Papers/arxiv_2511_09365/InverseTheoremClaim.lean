module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.InverseTheoremFourier

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2511_09365.AlmostPrimeDiophantine
import Papers.arxiv_2511_09365.Concatenation
import Papers.arxiv_2511_09365.InverseTheoremClaimAux

/-!
# General Averaging Claim and Refutation of Case 1 in the Inverse Theorem

This module proves the general dyadic averaging estimate Claim `\label{gen-avg-tau}` (both its
trivial $L^1$ bound and its Fourier-supremum bound via Diophantine concatenation and the
Gowers--Peluse box estimate) and derives the contradiction refuting `\label{eq306e}` from
`\label{lem4point3}` in Section 5.2 of Green and Sawhney (`arXiv:2511.09365v2`), under standard
Lean axioms.

## Main declarations

* `claim_gen_avg_l1`: the trivial $L^1$ upper bound in Claim `\label{gen-avg-tau}`.
* `genAvgC₁`, `genAvgCTau`: explicit absolute constants $C_1 \ge 1$ and $C_\tau > 0$ for Claim
  `\label{gen-avg-tau}`.
* `claim_gen_avg_fourier_spec`, `claim_gen_avg_fourier`: the Fourier-supremum bound in Claim
  `\label{gen-avg-tau}` with exponent $c = 1 / (4 C_1)$.
* `refute_eq306e_of_fourier`, `refute_eq306e`: refutation of `\label{eq306e}` via
  `\label{lem4point3}` and Claim `\label{gen-avg-tau}`.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2:
* `\label{gen-avg-tau}` (lines 617--620, 624--677): `claim_gen_avg_l1`,
  `claim_gen_avg_fourier_spec`, `claim_gen_avg_fourier`.
* Lines 621--623 (refutation of `\label{eq306e}` via `\label{lem4point3}`):
  `refute_eq306e_of_fourier`, `refute_eq306e`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Trivial L1 Bound in Claim `gen-avg-tau` -/

/-- Trivial $L^1$ bound in Claim `\label{gen-avg-tau}`: for any $1$-bounded $f_1$,
the subblock average of correlation norms is bounded by $\mathbb{E}_{x \in [X, 2X)} |\psi(x)|$. -/
theorem claim_gen_avg_l1 (S₁ S₂ I : Finset ℕ) (X : ℝ) (lam : ℕ) (f₁ ψ : ℤ → ℂ)
    (hf₁ : IsOneBounded f₁) :
    (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
      (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ :
            ℂ)))).re ≤
      (unifAvg (dyadicInterval X) (fun x ↦ (‖ψ (x : ℤ)‖ : ℂ))).re := by
  have hL1_nn : 0 ≤ (unifAvg (dyadicInterval X) (fun x ↦ (‖ψ (x : ℤ)‖ : ℂ))).re := by
    rw [unifAvg_ofReal_re]; positivity
  have hinner : ∀ p₁ p₂ : ℕ,
      ‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ ≤
      (unifAvg (dyadicInterval X) (fun x ↦ (‖ψ (x : ℤ)‖ : ℂ))).re := fun p₁ p₂ ↦ by
    rw [unifAvg_def, unifAvg_ofReal_re, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [norm_mul]
    have hI_le : ‖unifAvg I (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ
            (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))‖ ≤ 1 := by
      refine norm_unifAvg_le I _ zero_le_one fun n _ ↦ ?_
      rw [norm_mul, Complex.norm_conj]
      calc ‖f₁ _‖ * ‖f₁ _‖ ≤ 1 * ‖f₁ _‖ := mul_le_mul_of_nonneg_right (hf₁ _) (norm_nonneg _)
        _ ≤ 1 := by linarith [hf₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))]
    calc ‖ψ (x : ℤ)‖ * ‖unifAvg I _‖ ≤ ‖ψ (x : ℤ)‖ * 1 :=
          mul_le_mul_of_nonneg_left hI_le (norm_nonneg _)
      _ = ‖ψ (x : ℤ)‖ := mul_one _
  have hS₂_le : ∀ p₁ : ℕ,
      (unifAvg S₂ (fun p₂ ↦
        (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re ≤
        (unifAvg (dyadicInterval X) (fun x ↦ (‖ψ (x : ℤ)‖ : ℂ))).re := fun p₁ ↦
    unifAvg_re_le_of_le hL1_nn fun p₂ _ ↦ hinner p₁ p₂
  have hrew : (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
        (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re =
      (unifAvg S₁ (fun p₁ ↦ ((unifAvg S₂ (fun p₂ ↦
        (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ :
                ℂ))).re : ℂ))).re := by
    rw [unifAvg_re_eq, unifAvg_ofReal_re]
  rw [hrew]
  exact unifAvg_re_le_of_le hL1_nn fun p₁ _ ↦ hS₂_le p₁

/-! ### 2. Absolute Constants and Helpers for Claim `gen-avg-tau` -/

private noncomputable def diophExpConst : ℝ :=
  (crit_estimate_of_disjoint_eta 1 le_rfl).choose

private lemma one_le_diophExpConst : 1 ≤ diophExpConst :=
  (crit_estimate_of_disjoint_eta 1 le_rfl).choose_spec.1

private noncomputable def concatDelta0 : ℝ :=
  input_concat_iter.choose

private lemma concatDelta0_bounds : 0 < concatDelta0 ∧ concatDelta0 < 1 / 2 :=
  ⟨input_concat_iter.choose_spec.1, input_concat_iter.choose_spec.2.1⟩

private noncomputable def concatExpConst : ℝ :=
  input_concat_iter.choose_spec.2.2.choose

private lemma one_le_concatExpConst : 1 ≤ concatExpConst :=
  input_concat_iter.choose_spec.2.2.choose_spec.1

private noncomputable def combinedExpA : ℝ :=
  concatExpConst * diophExpConst ^ 2

private lemma one_le_combinedExpA : 1 ≤ combinedExpA := by
  have h1 : 1 ≤ concatExpConst := one_le_concatExpConst
  have h2 : 1 ≤ diophExpConst ^ 2 := one_le_pow₀ one_le_diophExpConst
  dsimp only [combinedExpA]
  nlinarith

/-- Absolute integer exponent $C_1 \ge 1$ in Claim `\label{gen-avg-tau}`, yielding
$c = 1 / (4 C_1)$. -/
noncomputable def genAvgC₁ : ℕ :=
  Nat.ceil (4 * combinedExpA) + 2

/-- Positivity bound $1 \le \mathrm{genAvgC}_1$. -/
theorem one_le_genAvgC₁ : 1 ≤ genAvgC₁ := by
  dsimp only [genAvgC₁]; omega

private lemma genAvgC₁_ge_six : 6 ≤ genAvgC₁ := by
  have hA : (4 : ℝ) ≤ 4 * combinedExpA := by linarith [one_le_combinedExpA]
  have h4 : (4 : ℝ) ≤ (Nat.ceil (4 * combinedExpA) : ℝ) := hA.trans (Nat.le_ceil _)
  have hc : 4 ≤ Nat.ceil (4 * combinedExpA) := by exact_mod_cast h4
  dsimp only [genAvgC₁]; omega

private lemma genAvgC₁_ge_four_mul_add_one : 4 * combinedExpA + 1 ≤ (genAvgC₁ : ℝ) := by
  have h1 : 4 * combinedExpA ≤ (Nat.ceil (4 * combinedExpA) : ℝ) := Nat.le_ceil _
  dsimp only [genAvgC₁]; push_cast; linarith

private noncomputable def genAvgTau0 : ℝ :=
  min concatDelta0 ((1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA))

private lemma genAvgTau0_bounds :
    0 < genAvgTau0 ∧ genAvgTau0 < 1 / 2 ∧ genAvgTau0 ≤ concatDelta0 ∧
      genAvgTau0 ≤ (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA) := by
  have hA : 1 ≤ combinedExpA := one_le_combinedExpA
  have h1 : 0 < concatDelta0 := concatDelta0_bounds.1
  have h2 : concatDelta0 < 1 / 2 := concatDelta0_bounds.2
  have h3 : 0 < (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA) := by positivity
  refine ⟨lt_min h1 h3, lt_of_le_of_lt (min_le_left _ _) h2, min_le_left _ _, min_le_right _ _⟩

/-- Absolute leading constant $C_\tau > 0$ in Claim `\label{gen-avg-tau}`. -/
noncomputable def genAvgCTau : ℝ :=
  genAvgTau0⁻¹

/-- Strict positivity of `genAvgCTau`. -/
theorem genAvgCTau_pos : 0 < genAvgCTau :=
  inv_pos.mpr genAvgTau0_bounds.1

private lemma half_le_card_dyadicInterval {X : ℝ} (hX : 2 ≤ X) :
    X / 2 ≤ ((dyadicInterval X).card : ℝ) := by
  have hle : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
  have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : 2 * X ≤ (⌈2 * X⌉₊ : ℝ) := Nat.le_ceil _
  rw [dyadicInterval_def, Nat.card_Ico, Nat.cast_sub hle]
  linarith

private lemma almostPrimeSubblock_isDiophantine {N k : ℕ} {P'₁ P'₂ : ℝ} {a b j : Fin k → ℕ}
    (hk : 1 ≤ k) (hk_log : (k : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (U₀ : ℝ) (hU₀ : U₀ ≤ Real.log (Real.log (N : ℝ)))
    (hcrit : ∀ {N' k' : ℕ} {P₁' P₂' : ℝ} {M : Fin k' → ℕ},
      1 ≤ k' → (k' : ℝ) ≤ Real.log (Real.log (N' : ℝ)) →
      U₀ ≤ Real.log (Real.log (N' : ℝ)) →
      Real.exp (Real.exp ((Real.log (Real.log (N' : ℝ))) ^ (1 / 10 : ℝ))) ≤ P₁' →
      P₂' < Real.exp ((Real.log (N' : ℝ)) ^ (1 / 4 : ℝ)) →
      (∀ ℓ, P₁' ≤ (M ℓ : ℝ) ∧ (M ℓ : ℝ) < P₂') →
      ∀ i, ((k' : ℝ) ^ k' * ∏ r, Real.log (M r : ℝ)) ^ diophExpConst < (M i : ℝ))
    (hP'₁ : Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁)
    (hP'₂ : P'₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)))
    (hab_rng : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂)
    (ha64 : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab4 : ∀ ℓ, 4 * a ℓ ≤ b ℓ)
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (hj : ∀ ℓ, j ℓ < subdyadicSteps k (a ℓ) (b ℓ))
    (hpts : ∀ ℓ, a ℓ ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ∧
      subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ≤ b ℓ) :
    IsDiophantine diophExpConst (k : ℝ)
      (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ))
      ((almostPrimeSubblock a b j).image (Nat.cast : ℕ → ℤ)) := by
  let M : Fin k → ℕ := fun ℓ ↦ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ)
  let η : Fin k → ℝ := fun ℓ ↦ subdyadicEta k (a ℓ) (b ℓ) (j ℓ)
  have hη : ∀ ℓ, 1 / (8 * (k : ℝ)) ≤ η ℓ ∧ η ℓ ≤ 1 / (4 * (k : ℝ)) := fun ℓ ↦
    (subdyadic_interval_props hk (ha64 ℓ) (hab4 ℓ)).2.2.2.2.1 (j ℓ) (hj ℓ)
  obtain ⟨hJ_props, _, _⟩ := subdyadic_tuple_props hk ha64 hab4 hdisj
  let J : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ))
  have hjJ : j ∈ J := Fintype.mem_piFinset.mpr fun ℓ ↦ Finset.mem_range.mpr (hj ℓ)
  have hdisj_M : Pairwise (fun ℓ₁ ℓ₂ ↦
      Disjoint (Set.Ico (M ℓ₁ : ℝ) ((1 + η ℓ₁) * (M ℓ₁ : ℝ)))
        (Set.Ico (M ℓ₂ : ℝ) ((1 + η ℓ₂) * (M ℓ₂ : ℝ)))) := (hJ_props j hjJ).2
  have hM_rng : ∀ ℓ, P'₁ ≤ (M ℓ : ℝ) ∧ (M ℓ : ℝ) < P'₂ := fun ℓ ↦ by
    have ha_le : (a ℓ : ℝ) ≤ (M ℓ : ℝ) := by exact_mod_cast (hpts ℓ).1
    have hb_ge : (M ℓ : ℝ) ≤ (b ℓ : ℝ) := by exact_mod_cast (hpts ℓ).2
    exact ⟨(hab_rng ℓ).1.trans ha_le, hb_ge.trans_lt (hab_rng ℓ).2⟩
  have hQ_lt := hcrit hk hk_log hU₀ hP'₁ hP'₂ hM_rng
  have hraw := (crit_estimate_of_disjoint_eta 1 le_rfl).choose_spec.2 hk M η hη hdisj_M hQ_lt
  change IsDiophantine diophExpConst (k : ℝ) ((∏ ℓ, (M ℓ : ℝ)) ^ 1) _ at hraw
  have hS_eq : ((Fintype.piFinset fun ℓ ↦
      (Finset.Ico (M ℓ) ⌈(1 + η ℓ) * (M ℓ : ℝ)⌉₊).filter Nat.Prime).image
        (fun p ↦ ∏ ℓ, ((p ℓ : ℤ) ^ 1))) =
      (almostPrimeSubblock a b j).image (Nat.cast : ℕ → ℤ) := by
    have hmcP : ∀ ℓ, (Finset.Ico (M ℓ) ⌈(1 + η ℓ) * (M ℓ : ℝ)⌉₊).filter Nat.Prime =
        subdyadicPrimeBlock k (a ℓ) (b ℓ) (j ℓ) := fun ℓ ↦ by
      rw [subdyadicPrimeBlock_def,
        (subdyadic_interval_props hk (ha64 ℓ) (hab4 ℓ)).2.2.2.2.2.1 (j ℓ) (hj ℓ)]
    simp_rw [hmcP, pow_one, ← Nat.cast_prod]
    rw [almostPrimeSubblock_def, Finset.image_image]
    rfl
  rw [hS_eq, pow_one] at hraw
  exact hraw

private lemma tau_div_k_pow_le_concat_pow {τ : ℝ} {k : ℕ}
    (hτ0 : 0 < τ) (hτ_hi : τ ≤ genAvgTau0) (hk : 1 ≤ k) :
    (τ / (k : ℝ)) ^ genAvgC₁ ≤
      (1 / 2 : ℝ) * (((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hA : 1 ≤ combinedExpA := one_le_combinedExpA
  have hC₁_ge : 4 * combinedExpA + 1 ≤ (genAvgC₁ : ℝ) := genAvgC₁_ge_four_mul_add_one
  have hτ0_lt1 : genAvgTau0 < 1 := genAvgTau0_bounds.2.1.trans (by norm_num)
  have hτ0_pos : 0 < genAvgTau0 := genAvgTau0_bounds.1
  have h1 : τ ^ ((genAvgC₁ : ℝ) - 4 * combinedExpA) ≤
      (1 / 2 : ℝ) * (16 : ℝ) ^ (-combinedExpA) := by
    have hexp1 : 1 ≤ (genAvgC₁ : ℝ) - 4 * combinedExpA := by linarith
    calc τ ^ ((genAvgC₁ : ℝ) - 4 * combinedExpA)
        ≤ genAvgTau0 ^ ((genAvgC₁ : ℝ) - 4 * combinedExpA) :=
          Real.rpow_le_rpow hτ0.le hτ_hi (by linarith)
      _ ≤ genAvgTau0 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hτ0_pos hτ0_lt1.le hexp1
      _ = genAvgTau0 := Real.rpow_one _
      _ ≤ (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA) := genAvgTau0_bounds.2.2.2
      _ ≤ (1 / 2 : ℝ) * (16 : ℝ) ^ (-combinedExpA) := by gcongr; norm_num
  have hk_pow : (k : ℝ) ^ (-(genAvgC₁ : ℝ)) ≤ (k : ℝ) ^ (-combinedExpA) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
  have hlhs : (τ / (k : ℝ)) ^ genAvgC₁ =
      τ ^ ((genAvgC₁ : ℝ) - 4 * combinedExpA) * τ ^ (4 * combinedExpA) *
        (k : ℝ) ^ (-(genAvgC₁ : ℝ)) := by
    rw [← Real.rpow_natCast (τ / (k : ℝ)) genAvgC₁, Real.div_rpow hτ0.le hk_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hτ0]
    congr 2; ring
  have hrhs_part : (((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA =
      (16 : ℝ) ^ (-combinedExpA) * τ ^ (4 * combinedExpA) * (k : ℝ) ^ (-combinedExpA) := by
    rw [Real.div_rpow (by positivity) hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
      show (τ / 2) ^ 4 = (16 : ℝ)⁻¹ * τ ^ 4 by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast τ 4,
      ← Real.rpow_mul hτ0.le, ← Real.rpow_neg_one (16 : ℝ), ← Real.rpow_mul (by norm_num),
      neg_one_mul, Nat.cast_ofNat]
  have hrhs : (1 / 2 : ℝ) * (((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA =
      ((1 / 2 : ℝ) * (16 : ℝ) ^ (-combinedExpA)) * τ ^ (4 * combinedExpA) *
        (k : ℝ) ^ (-combinedExpA) := by
    rw [hrhs_part]; ring
  rw [hlhs, hrhs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hk_pow (by positivity)
    (by positivity)

private lemma fourier_lower_of_concat_box {X τ : ℝ} {k H : ℕ}
    (hX : 2 ≤ X) (hk : 1 ≤ k) (hτ0 : 0 < τ) (hτ_hi : τ ≤ genAvgTau0)
    (hH_lb : (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ (2 * genAvgC₁) * X) ≤ (H : ℝ)) :
    (τ / (k : ℝ)) ^ (4 * genAvgC₁) * X ≤
      (1 / 150 : ℝ) * Real.sqrt ((((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA) *
        (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt X := by
  have hA : 1 ≤ combinedExpA := one_le_combinedExpA
  have hX_pos : 0 < X := by linarith
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  let u : ℝ := τ / (k : ℝ)
  have hu_pos : 0 < u := div_pos hτ0 hk_pos
  have hu_le : u ≤ genAvgTau0 := (div_le_self hτ0.le hk_ge1).trans hτ_hi
  have hbase_sqrt : (16 : ℝ) ^ (-combinedExpA / 2) * u ^ (2 * combinedExpA) ≤
      Real.sqrt ((((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA) := by
    have hk_pow : (k : ℝ) ^ (-(4 * combinedExpA)) ≤ (k : ℝ) ^ (-combinedExpA) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    have hineq : (16 : ℝ) ^ (-combinedExpA) * u ^ (4 * combinedExpA) ≤
        (((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA := by
      have hl : (16 : ℝ) ^ (-combinedExpA) * u ^ (4 * combinedExpA) =
          (16 : ℝ) ^ (-combinedExpA) * τ ^ (4 * combinedExpA) *
            (k : ℝ) ^ (-(4 * combinedExpA)) := by
        dsimp [u]
        rw [Real.div_rpow hτ0.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
        ring
      have hr : (((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA =
          (16 : ℝ) ^ (-combinedExpA) * τ ^ (4 * combinedExpA) *
            (k : ℝ) ^ (-combinedExpA) := by
        rw [Real.div_rpow (by positivity) hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
          show (τ / 2) ^ 4 = (16 : ℝ)⁻¹ * τ ^ 4 by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast τ 4,
          ← Real.rpow_mul hτ0.le, ← Real.rpow_neg_one (16 : ℝ), ← Real.rpow_mul (by norm_num),
          neg_one_mul, Nat.cast_ofNat]
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hk_pow (by positivity)
    have hsq_eq : Real.sqrt ((16 : ℝ) ^ (-combinedExpA) * u ^ (4 * combinedExpA)) =
        (16 : ℝ) ^ (-combinedExpA / 2) * u ^ (2 * combinedExpA) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hu_pos.le]
      congr 2 <;> ring
    rw [← hsq_eq]
    exact Real.sqrt_le_sqrt hineq
  have hH_rpow : (1 / 4 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * X ^ (3 / 2 : ℝ) ≤
      (H : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * (u ^ (2 * genAvgC₁) * X)) ^ (3 / 2 : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hH_lb (by norm_num)
    have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hrw : ((1 / 2 : ℝ) * (u ^ (2 * genAvgC₁) * X)) ^ (3 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * X ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hX_pos.le,
        ← Real.rpow_natCast u (2 * genAvgC₁), ← Real.rpow_mul hu_pos.le, ← mul_assoc]
      congr 2; congr 1; push_cast; ring
    rw [hrw] at h1
    calc (1 / 4 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * X ^ (3 / 2 : ℝ)
        ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * X ^ (3 / 2 : ℝ) := by gcongr
      _ ≤ (H : ℝ) ^ (3 / 2 : ℝ) := h1
  have hX_div : X ^ (3 / 2 : ℝ) / Real.sqrt X = X := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le,
      ← Real.rpow_add hX_pos, show (3 / 2 : ℝ) + -(1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
  have hu_absorb : u ^ (4 * (genAvgC₁ : ℝ)) ≤
      ((1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA / 2)) *
        u ^ (2 * combinedExpA + 3 * (genAvgC₁ : ℝ)) := by
    have hC₁_ge := genAvgC₁_ge_four_mul_add_one
    have hexp1 : 1 ≤ (genAvgC₁ : ℝ) - 2 * combinedExpA := by linarith
    have hτ0_lt1 : genAvgTau0 < 1 := genAvgTau0_bounds.2.1.trans (by norm_num)
    have h16_le : (16 : ℝ) ^ (-combinedExpA) ≤ (16 : ℝ) ^ (-combinedExpA / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hu_small : u ^ ((genAvgC₁ : ℝ) - 2 * combinedExpA) ≤
        (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA / 2) := by
      calc u ^ ((genAvgC₁ : ℝ) - 2 * combinedExpA)
          ≤ genAvgTau0 ^ ((genAvgC₁ : ℝ) - 2 * combinedExpA) :=
            Real.rpow_le_rpow hu_pos.le hu_le (by linarith)
        _ ≤ genAvgTau0 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge genAvgTau0_bounds.1 hτ0_lt1.le hexp1
        _ = genAvgTau0 := Real.rpow_one _
        _ ≤ (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA) := genAvgTau0_bounds.2.2.2
        _ ≤ (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA / 2) := by gcongr
    have hu_split : u ^ (4 * (genAvgC₁ : ℝ)) =
        u ^ ((genAvgC₁ : ℝ) - 2 * combinedExpA) *
          u ^ (2 * combinedExpA + 3 * (genAvgC₁ : ℝ)) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    rw [hu_split]
    exact mul_le_mul_of_nonneg_right hu_small (by positivity)
  have hu_pow_nat : (τ / (k : ℝ)) ^ (4 * genAvgC₁) = u ^ (4 * (genAvgC₁ : ℝ)) := by
    dsimp [u]
    rw [← Real.rpow_natCast (τ / (k : ℝ)) (4 * genAvgC₁), Nat.cast_mul, Nat.cast_ofNat]
  calc (τ / (k : ℝ)) ^ (4 * genAvgC₁) * X
      = u ^ (4 * (genAvgC₁ : ℝ)) * X := by rw [hu_pow_nat]
    _ ≤ (((1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA / 2)) *
          u ^ (2 * combinedExpA + 3 * (genAvgC₁ : ℝ))) * X := by gcongr
    _ = (1 / 150 : ℝ) * ((16 : ℝ) ^ (-combinedExpA / 2) * u ^ (2 * combinedExpA)) *
          ((1 / 4 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * X ^ (3 / 2 : ℝ)) / Real.sqrt X := by
        have hu_add : u ^ (2 * combinedExpA + 3 * (genAvgC₁ : ℝ)) =
            u ^ (2 * combinedExpA) * u ^ (3 * (genAvgC₁ : ℝ)) := Real.rpow_add hu_pos _ _
        rw [hu_add]
        calc ((1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA / 2) *
              (u ^ (2 * combinedExpA) * u ^ (3 * (genAvgC₁ : ℝ)))) * X
            = (1 / 150 : ℝ) * ((16 : ℝ) ^ (-combinedExpA / 2) * u ^ (2 * combinedExpA)) *
                ((1 / 4 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * X) := by ring
          _ = (1 / 150 : ℝ) * ((16 : ℝ) ^ (-combinedExpA / 2) * u ^ (2 * combinedExpA)) *
                ((1 / 4 : ℝ) * u ^ (3 * (genAvgC₁ : ℝ)) * (X ^ (3 / 2 : ℝ) / Real.sqrt X)) := by
              rw [hX_div]
          _ = _ := by ring
    _ ≤ (1 / 150 : ℝ) * Real.sqrt ((((τ / 2) ^ 4) / (k : ℝ)) ^ combinedExpA) *
          (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt X := by gcongr

private lemma concat_box_to_fourier
    {δ L' D₁ D₂ X : ℝ} {T₁ T₂ H : ℕ} {S₁ S₂ : Finset ℤ} {ψ : ℤ → ℂ}
    (hδ0 : 0 < δ) (hδ : δ ≤ concatDelta0)
    (hL' : 1 ≤ L') (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hX : 2 ≤ X)
    (hT₁ : 1 ≤ T₁) (hT₂ : 1 ≤ T₂) (hH : 1 ≤ H)
    (hS₁_dioph : IsDiophantine diophExpConst L' D₁ S₁)
    (hS₂_dioph : IsDiophantine diophExpConst L' D₂ S₂)
    (hS₁_diam : ∀ s ∈ S₁, |(s : ℝ)| ≤ 4 * D₁)
    (hS₂_diam : ∀ s ∈ S₂, |(s : ℝ)| ≤ 4 * D₂)
    (hD₁_ge : (L' / δ) ^ combinedExpA ≤ D₁)
    (hD₂_ge : (L' / δ) ^ combinedExpA ≤ D₂)
    (hT₁_ge : (L' / δ) ^ combinedExpA ≤ (T₁ : ℝ))
    (hT₂_ge : (L' / δ) ^ combinedExpA ≤ (T₂ : ℝ))
    (hTD₁_le : (T₁ : ℝ) * D₁ ≤ (δ / L') ^ combinedExpA * X)
    (hTD₂_le : (T₂ : ℝ) * D₂ ≤ (δ / L') ^ combinedExpA * X)
    (hH₁_le : (H : ℝ) ≤ (δ / L') ^ combinedExpA * ((T₁ : ℝ) * D₁))
    (hH₂_le : (H : ℝ) ≤ (δ / L') ^ combinedExpA * ((T₂ : ℝ) * D₂))
    (hψ : IsOneBounded ψ)
    (hψ_supp : ∀ n : ℤ, (∀ x ∈ dyadicInterval X, n ≠ (x : ℤ)) → ψ n = 0)
    (hbox : δ ≤ (unifAvg (dyadicInterval X) (fun n ↦
      unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg S₁ (fun s₁ ↦
            unifAvg S₂ (fun s₂ ↦
              diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))))))).re) :
    (1 / 150 : ℝ) * Real.sqrt ((δ / L') ^ combinedExpA) * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt X ≤
      complexDyadicFourierSup X ψ := by
  have hδ' : δ ≤ input_concat_iter.choose := hδ
  have hD₁_ge' :
      (L' / δ) ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) ≤ D₁ :=
    hD₁_ge
  have hD₂_ge' :
      (L' / δ) ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) ≤ D₂ :=
    hD₂_ge
  have hT₁_ge' :
      (L' / δ) ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) ≤ (T₁ : ℝ) :=
    hT₁_ge
  have hT₂_ge' :
      (L' / δ) ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) ≤ (T₂ : ℝ) :=
    hT₂_ge
  have hTD₁_le' : (T₁ : ℝ) * D₁ ≤
      (δ / L') ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) * X :=
    hTD₁_le
  have hTD₂_le' : (T₂ : ℝ) * D₂ ≤
      (δ / L') ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) * X :=
    hTD₂_le
  have hH₁_le' : (H : ℝ) ≤
      (δ / L') ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) *
        ((T₁ : ℝ) * D₁) :=
    hH₁_le
  have hH₂_le' : (H : ℝ) ≤
      (δ / L') ^ (input_concat_iter.choose_spec.2.2.choose * diophExpConst ^ 2) *
        ((T₂ : ℝ) * D₂) :=
    hH₂_le
  obtain ⟨q₁, q₂, hq₁, hq₂, _, _, hconcat_box⟩ :=
    input_concat_iter.choose_spec.2.2.choose_spec.2
      hδ0 hδ' one_le_diophExpConst hL' hD₁ hD₂ hX hT₁ hT₂ hH hH
      hS₁_dioph hS₂_dioph hS₁_diam hS₂_diam hD₁_ge' hD₂_ge' hT₁_ge' hT₂_ge'
      hTD₁_le' hTD₂_le' hH₁_le' hH₂_le' hψ hbox
  have hconcat_box' : (δ / L') ^ combinedExpA ≤
      (unifAvg (intervalIcc ⌊2 * X⌋₊) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun h₁ ↦
          unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun h₂ ↦
            diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
              (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re := hconcat_box
  exact gowers_box_to_complexDyadicFourierSup hX hH hq₁ hq₂ hψ hψ_supp hconcat_box'

/-! ### 3. Main Fourier Bound in Claim `gen-avg-tau` -/

/-- Explicit-constant form of the Fourier bound in Claim `\label{gen-avg-tau}` with
$C_1 = \mathrm{genAvgC}_1$, $c = 1 / (4 \mathrm{genAvgC}_1)$, and $C_\tau = \mathrm{genAvgCTau}$. -/
theorem claim_gen_avg_fourier_spec (C₂ : ℕ) (_hC₂ : 1 ≤ C₂) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ} {a b j₁ j₂ : Fin k → ℕ}
        {a_I b_I : ℕ} {f₁ ψ : ℤ → ℂ} {M : ℝ},
        0 < δ → δ ≤ δ₀ →
        1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P₁ ≤ X → X ≤ P₂ →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
        (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
        (almostPrimeSubblock a b j₁).Nonempty →
        (almostPrimeSubblock a b j₂).Nonempty →
        (∀ p ∈ almostPrimeSubblock a b j₁, (p : ℝ) ≤ P'₂) →
        (∀ p ∈ almostPrimeSubblock a b j₂, (p : ℝ) ≤ P'₂) →
        Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) →
        a_I < b_I →
        IsOneBounded f₁ →
        0 ≤ M →
        (∀ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖ ≤ M) →
        let c : ℝ := 1 / (4 * (genAvgC₁ : ℝ))
        (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
          unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
            (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I)
              (fun n ↦ f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re ≤
          genAvgCTau * ((k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ) ^ c * M ^ (1 - c) +
            (Real.log X) ^ (-(C₂ : ℝ)) * M) := by
  obtain ⟨U₀_crit, hU₀_crit2, hcrit⟩ := crit_cond_of_large diophExpConst one_le_diophExpConst
  obtain ⟨U₀_Y, hU₀_Y2, hY_lb⟩ := concat_Y_lower_of_large combinedExpA one_le_combinedExpA C₂
  obtain ⟨U₀_TH, hU₀_TH2, hTH_bd⟩ := T_H_bounds_of_large genAvgC₁ combinedExpA
    one_le_combinedExpA C₂
  obtain ⟨U₀_sh, hU₀_sh2, hshift_I⟩ := shift_error_I_le C₂
  let U₀ : ℝ := max U₀_crit (max U₀_Y (max U₀_TH U₀_sh))
  have hU₀2 : 2 ≤ U₀ := hU₀_crit2.trans (le_max_left _ _)
  let δ₀ : ℝ := min (1 / 3 : ℝ) U₀⁻¹
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hδ₀_half : δ₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ₀, hδ₀_pos, hδ₀_half, ?_⟩
  intro δ N k lam P₁ P₂ P'₁ P'₂ X a b j₁ j₂ a_I b_I f₁ ψ M
    hδ0 hδ hk1 hk_log hinvδ _hk_δ hP'₁ _hP'₁_lt hP'₂_lt _hP₁_lt hP₂_lt hP'₂_10
    _hlam1 hlam_hi hX_lo hX_hi hab_rng hab_step hdisj hj₁ hj₂ hne₁ hne₂ hle₁ hle₂
    hI_len hI_lt hf₁ hM0 hψ_M c
  have hC₁_ge1 := one_le_genAvgC₁
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by
    have h1 : (1 : ℝ) ≤ (genAvgC₁ : ℝ) := by exact_mod_cast hC₁_ge1
    dsimp [c]; rw [div_lt_one (by positivity)]; linarith
  have hc_ne0 : 1 - c ≠ 0 := by linarith
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hψ_zero : ∀ x ∈ dyadicInterval X, ψ (x : ℤ) = 0 := fun x hx ↦
      norm_le_zero_iff.mp (hψ_M x hx)
    have hinner_zero : ∀ p₁ p₂ : ℕ,
        unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) = 0 :=
      fun p₁ p₂ ↦ by
        rw [unifAvg_def]
        have hsum : ∑ x ∈ dyadicInterval X, ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [hψ_zero x hx]
        rw [hsum, mul_zero]
    simp_rw [hinner_zero, norm_zero, Complex.ofReal_zero]
    have hzero_avg : (unifAvg (almostPrimeSubblock a b j₁) (fun _ ↦
        unifAvg (almostPrimeSubblock a b j₂) (fun _ ↦ (0 : ℂ)))).re = 0 := by
      simp [unifAvg_def]
    rw [hzero_avg, Real.zero_rpow hc_ne0]
    simp
  have hU_ge : U₀ ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : U₀ ≤ δ₀⁻¹ := by
      rw [le_inv_comm₀ (by linarith only [hU₀2]) hδ₀_pos]; exact min_le_right _ _
    have h2 : δ₀⁻¹ ≤ 1 / δ := by rw [one_div]; exact inv_anti₀ hδ0 hδ
    linarith only [h1, h2, hinvδ]
  have hU_crit : U₀_crit ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hU_ge
  have hU_Y : U₀_Y ≤ Real.log (Real.log (N : ℝ)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hU_ge
  have hU_TH : U₀_TH ≤ Real.log (Real.log (N : ℝ)) :=
    ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hU_ge
  have hU_sh : U₀_sh ≤ Real.log (Real.log (N : ℝ)) :=
    ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hU_ge
  have hloglogN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith only [hU₀2, hU_ge]
  have hP'₁_ge2 : 2 ≤ P'₁ :=
    (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      ((Real.exp_le_exp.mpr (Real.one_le_exp (Real.rpow_nonneg hloglogN_nn _))).trans hP'₁)
  have hX2 : 2 ≤ X := by linarith only [hP'₁_ge2, _hP'₁_lt, hP'₂_lt, hX_lo]
  have hX_pos : 0 < X := by linarith only [hX2]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX2])
  let ψ₁ : ℤ → ℂ := fun z ↦
    if z ∈ (dyadicInterval X).image (Nat.cast : ℕ → ℤ) then ψ z / (M : ℂ) else 0
  have hψ₁_bdd : IsOneBounded ψ₁ := fun z ↦ by
    dsimp [ψ₁]; split_ifs with hmem
    · rw [Finset.mem_image] at hmem
      obtain ⟨x, hx, rfl⟩ := hmem
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_le_one hM_pos]
      exact hψ_M x hx
    · simp
  have hψ₁_supp : ∀ n : ℤ, (∀ x ∈ dyadicInterval X, n ≠ (x : ℤ)) → ψ₁ n = 0 := fun n hn ↦ by
    dsimp [ψ₁]; refine ite_eq_right_iff.mpr fun hmem ↦ ?_
    rw [Finset.mem_image] at hmem
    obtain ⟨x, hx, hxn⟩ := hmem
    exact absurd hxn.symm (hn x hx)
  have hψ₁_fourier : complexDyadicFourierSup X ψ₁ ≤ complexDyadicFourierSup X ψ / M := by
    rw [complexDyadicFourierSup_def]
    refine Real.sSup_le ?_ (div_nonneg (complexDyadicFourierSup_nonneg X ψ) hM_pos.le)
    rintro _ ⟨θ, rfl⟩
    dsimp only
    have hsum : ∑ x ∈ dyadicInterval X, ψ₁ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ)) =
        (M : ℂ)⁻¹ *
          ∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hmem : (x : ℤ) ∈ (dyadicInterval X).image (Nat.cast : ℕ → ℤ) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      dsimp [ψ₁]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmem hc, div_eq_inv_mul]; ring
    rw [hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hM_pos.le
    rw [complexDyadicFourierSup_def]
    exact le_csSup ⟨∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖, by
      rintro _ ⟨θ', rfl⟩
      calc ‖∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp (θ' * (x : ℝ))‖
          ≤ ∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ) * CircleMethod.stdExp (θ' * (x : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖ :=
            Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, CircleMethod.norm_stdExp, mul_one]⟩
      ⟨θ, rfl⟩
  let S₁ := almostPrimeSubblock a b j₁
  let S₂ := almostPrimeSubblock a b j₂
  let L_fn : (ℤ → ℂ) → ℝ := fun φ ↦
    (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
      (‖unifAvg (dyadicInterval X) (fun x ↦ φ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ
            (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re
  have hL_scale : L_fn ψ₁ = M⁻¹ * L_fn ψ := by
    have hinner : ∀ p₁ p₂ : ℕ,
        ‖unifAvg (dyadicInterval X) (fun x ↦ ψ₁ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ =
        M⁻¹ * ‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I)
          (fun n ↦ f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ := fun p₁ p₂ ↦ by
      have havg_eq :
          unifAvg (dyadicInterval X) (fun x ↦ ψ₁ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) =
          ((M⁻¹ : ℝ) : ℂ) * unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) *
            unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) := by
        rw [← unifAvg_const_mul_eq, unifAvg_def, unifAvg_def]
        congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmem : (x : ℤ) ∈ (dyadicInterval X).image (Nat.cast : ℕ → ℤ) :=
          Finset.mem_image.mpr ⟨x, hx, rfl⟩
        dsimp [ψ₁]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmem hc, div_eq_inv_mul]
        push_cast; ring
      rw [havg_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    dsimp only [L_fn]
    simp_rw [hinner, Complex.ofReal_mul, unifAvg_const_mul_eq, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let τ : ℝ := (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ₁) ^ c + (Real.log X) ^ (-(C₂ : ℝ))
  have hMτ_le : M * τ ≤ (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ) ^ c * M ^ (1 - c) +
      (Real.log X) ^ (-(C₂ : ℝ)) * M := by
    have hpow_c : (complexDyadicFourierSup X ψ₁) ^ c ≤
        (complexDyadicFourierSup X ψ) ^ c * M ^ (-c) := by
      calc (complexDyadicFourierSup X ψ₁) ^ c
          ≤ (complexDyadicFourierSup X ψ / M) ^ c :=
            Real.rpow_le_rpow (complexDyadicFourierSup_nonneg _ _) hψ₁_fourier hc0.le
        _ = (complexDyadicFourierSup X ψ) ^ c / M ^ c :=
            Real.div_rpow (complexDyadicFourierSup_nonneg _ _) hM_pos.le _
        _ = (complexDyadicFourierSup X ψ) ^ c * M ^ (-c) := by
            rw [div_eq_mul_inv, Real.rpow_neg hM_pos.le]
    have hM1c : M * M ^ (-c) = M ^ (1 - c) := by
      conv_lhs => lhs; rw [← Real.rpow_one M]
      rw [← Real.rpow_add hM_pos]; congr 1
    calc M * τ
        = (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ₁) ^ c * M +
            (Real.log X) ^ (-(C₂ : ℝ)) * M := by dsimp [τ]; ring
      _ ≤ (k : ℝ) / X ^ c * ((complexDyadicFourierSup X ψ) ^ c * M ^ (-c)) * M +
            (Real.log X) ^ (-(C₂ : ℝ)) * M := by gcongr
      _ = (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ) ^ c * (M * M ^ (-c)) +
            (Real.log X) ^ (-(C₂ : ℝ)) * M := by ring
      _ = _ := by rw [hM1c]
  change L_fn ψ ≤ genAvgCTau * ((k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ) ^ c *
      M ^ (1 - c) + (Real.log X) ^ (-(C₂ : ℝ)) * M)
  by_contra! hgt
  have hgt_M : genAvgCTau * (M * τ) < L_fn ψ :=
    (mul_le_mul_of_nonneg_left hMτ_le genAvgCTau_pos.le).trans_lt hgt
  have hgt_1 : genAvgCTau * τ < L_fn ψ₁ := by
    rw [hL_scale]
    calc genAvgCTau * τ = M⁻¹ * (genAvgCTau * (M * τ)) := by field_simp [hM_pos.ne']
      _ < M⁻¹ * L_fn ψ := mul_lt_mul_of_pos_left hgt_M (inv_pos.mpr hM_pos)
  have hL1_le1 : L_fn ψ₁ ≤ 1 := by
    refine (claim_gen_avg_l1 S₁ S₂ (Finset.Ico a_I b_I) X lam f₁ ψ₁ hf₁).trans ?_
    exact unifAvg_re_le_of_le zero_le_one fun x _ ↦ hψ₁_bdd _
  have hτ_lt_τ₀ : τ < genAvgTau0 := by
    have hlt1 : genAvgTau0⁻¹ * τ < 1 := by
      calc genAvgTau0⁻¹ * τ = genAvgCTau * τ := rfl
        _ < L_fn ψ₁ := hgt_1
        _ ≤ 1 := hL1_le1
    calc τ = genAvgTau0 * (genAvgTau0⁻¹ * τ) := by field_simp [genAvgTau0_bounds.1.ne']
      _ < genAvgTau0 * 1 := mul_lt_mul_of_pos_left hlt1 genAvgTau0_bounds.1
      _ = genAvgTau0 := mul_one _
  have hτ_log : (Real.log X) ^ (-(C₂ : ℝ)) ≤ τ := by
    have hnn : 0 ≤ (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ₁) ^ c :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        (Real.rpow_nonneg (complexDyadicFourierSup_nonneg _ _) _)
    exact le_add_of_nonneg_left hnn
  have hτ0 : 0 < τ := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogX_pos _) hτ_log
  have hτ_le_L : τ ≤ L_fn ψ₁ := by
    have h1 : 1 < genAvgCTau := by
      rw [genAvgCTau, one_lt_inv₀ genAvgTau0_bounds.1]
      exact genAvgTau0_bounds.2.1.trans (by norm_num)
    calc τ = 1 * τ := (one_mul _).symm
      _ ≤ genAvgCTau * τ := by gcongr
      _ ≤ L_fn ψ₁ := hgt_1.le
  let Y₁ : ℝ := ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₁ ℓ) : ℝ)
  let Y₂ : ℝ := ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₂ ℓ) : ℝ)
  have ha64 : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ := fun ℓ ↦ (hab_step ℓ).1
  have hab4 : ∀ ℓ, 4 * a ℓ ≤ b ℓ := fun ℓ ↦ (hab_step ℓ).2
  obtain ⟨hY₁_lo, hY₁_hi, hS₁_sub, hpts₁, hS₁_diam⟩ :=
    subblock_Y_bounds hk1 hP'₁_ge2 hab_rng ha64 hab4 hdisj hj₁ hne₁ hle₁
  obtain ⟨hY₂_lo, hY₂_hi, hS₂_sub, hpts₂, hS₂_diam⟩ :=
    subblock_Y_bounds hk1 hP'₁_ge2 hab_rng ha64 hab4 hdisj hj₂ hne₂ hle₂
  have hY₁_pos : 0 < Y₁ := by linarith only [hP'₁_ge2, hY₁_lo]
  have hY₂_pos : 0 < Y₂ := by linarith only [hP'₁_ge2, hY₂_lo]
  have hY₁_ge1 : 1 ≤ Y₁ := by linarith only [hP'₁_ge2, hY₁_lo]
  have hY₂_ge1 : 1 ≤ Y₂ := by linarith only [hP'₁_ge2, hY₂_lo]
  let T₁ : ℕ := ⌊(τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁⌋₊
  let T₂ : ℕ := ⌊(τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂⌋₊
  let H : ℕ := ⌊(τ / (k : ℝ)) ^ (2 * genAvgC₁) * X⌋₊
  obtain ⟨_, hT₁_bd, hH_bd⟩ := hTH_bd hk1 hk_log hU_TH hP'₁ hY₁_lo hY₁_hi hP'₂_10 hX_lo hτ_log
  obtain ⟨_, hT₂_bd, _⟩ := hTH_bd hk1 hk_log hU_TH hP'₁ hY₂_lo hY₂_hi hP'₂_10 hX_lo hτ_log
  have hcomb_nn : 0 ≤ ((k : ℝ) / ((τ / 2) ^ 4)) ^ combinedExpA :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hτ0]) 4)) _
  have hT₁_ge : ((k : ℝ) / ((τ / 2) ^ 4)) ^ combinedExpA ≤ (T₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁)
    change _ < (T₁ : ℝ) + 1 at hlt; linarith only [hT₁_bd, hlt]
  have hT₂_ge : ((k : ℝ) / ((τ / 2) ^ 4)) ^ combinedExpA ≤ (T₂ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂)
    change _ < (T₂ : ℝ) + 1 at hlt; linarith only [hT₂_bd, hlt]
  have hT₁_1 : 1 ≤ T₁ := Nat.floor_pos.mpr (by linarith only [hT₁_bd, hcomb_nn])
  have hT₂_1 : 1 ≤ T₂ := Nat.floor_pos.mpr (by linarith only [hT₂_bd, hcomb_nn])
  have hH_1 : 1 ≤ H := Nat.floor_pos.mpr (by linarith only [hH_bd, hcomb_nn])
  have hT₁_half : (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁) ≤ (T₁ : ℝ) := by
    have h2 : 2 ≤ (τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁ := by linarith only [hT₁_bd, hcomb_nn]
    have hlt := Nat.lt_floor_add_one ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁)
    change _ < (T₁ : ℝ) + 1 at hlt; linarith only [h2, hlt]
  have hT₂_half : (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂) ≤ (T₂ : ℝ) := by
    have h2 : 2 ≤ (τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂ := by linarith only [hT₂_bd, hcomb_nn]
    have hlt := Nat.lt_floor_add_one ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂)
    change _ < (T₂ : ℝ) + 1 at hlt; linarith only [h2, hlt]
  have hH_half : (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ (2 * genAvgC₁) * X) ≤ (H : ℝ) := by
    have h2 : 2 ≤ (τ / (k : ℝ)) ^ (2 * genAvgC₁) * X := by linarith only [hH_bd, hcomb_nn]
    have hlt := Nat.lt_floor_add_one ((τ / (k : ℝ)) ^ (2 * genAvgC₁) * X)
    change _ < (H : ℝ) + 1 at hlt; linarith only [h2, hlt]
  have hT₁_le : (T₁ : ℝ) ≤ (τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁ :=
    Nat.floor_le (div_nonneg (mul_nonneg (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg _)) _)
      hX_pos.le) hY₁_pos.le)
  have hT₂_le : (T₂ : ℝ) ≤ (τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂ :=
    Nat.floor_le (div_nonneg (mul_nonneg (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg _)) _)
      hX_pos.le) hY₂_pos.le)
  have hH_le : (H : ℝ) ≤ (τ / (k : ℝ)) ^ (2 * genAvgC₁) * X :=
    Nat.floor_le (mul_nonneg (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg _)) _) hX_pos.le)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hτk_le1 : τ / (k : ℝ) ≤ 1 := by
    have h1 : τ ≤ 1 := hτ_lt_τ₀.le.trans (genAvgTau0_bounds.2.1.le.trans (by norm_num))
    exact (div_le_self hτ0.le hk_ge1).trans h1
  have hshift_bd : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, ∀ t₁ ∈ intervalIcc T₁, ∀ t₂ ∈ intervalIcc T₂,
      let h_n : ℤ := -((lam : ℤ) * (p₁ : ℤ) * (t₂ : ℤ) + (lam : ℤ) * (p₂ : ℤ) * (t₁ : ℤ))
      let h_x : ℤ := (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ)
      2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ) +
        2 * (h_x.natAbs : ℝ) / ((dyadicInterval X).card : ℝ) ≤ τ / 2 := by
    intro p₁ hp₁ p₂ hp₂ t₁ ht₁ t₂ ht₂ h_n h_x
    have hp₁_le : (p₁ : ℝ) ≤ P'₂ := hle₁ p₁ hp₁
    have hp₂_le : (p₂ : ℝ) ≤ P'₂ := hle₂ p₂ hp₂
    have ht₁_T : (t₁ : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast (mem_intervalIcc.mp ht₁).2
    have ht₂_T : (t₂ : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast (mem_intervalIcc.mp ht₂).2
    have hpow_le1 : (τ / (k : ℝ)) ^ genAvgC₁ ≤ 1 :=
      pow_le_one₀ (div_nonneg hτ0.le (Nat.cast_nonneg k)) hτk_le1
    have ht₁_X : (t₁ : ℝ) ≤ X :=
      ht₁_T.trans (hT₁_le.trans ((div_le_self
        (mul_nonneg (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg k)) _) hX_pos.le)
          hY₁_ge1).trans (mul_le_of_le_one_left hX_pos.le hpow_le1)))
    have ht₂_X : (t₂ : ℝ) ≤ X :=
      ht₂_T.trans (hT₂_le.trans ((div_le_self
        (mul_nonneg (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg k)) _) hX_pos.le)
          hY₂_ge1).trans (mul_le_of_le_one_left hX_pos.le hpow_le1)))
    have hI_err := hshift_I hU_sh (hP'₂_lt.trans _hP₁_lt) hP₂_lt hX_hi hX2 hlam_hi hI_len
      hp₁_le hp₂_le ht₁_X ht₂_X hτ_log
    have hx_err : 2 * (h_x.natAbs : ℝ) / ((dyadicInterval X).card : ℝ) ≤ τ / 4 := by
      have hp₁_2Y : (p₁ : ℝ) < 2 * Y₁ := (mem_dyadicInterval.mp (hS₁_sub hp₁)).2
      have hp₂_2Y : (p₂ : ℝ) < 2 * Y₂ := (mem_dyadicInterval.mp (hS₂_sub hp₂)).2
      have hpt₁ : (p₁ : ℝ) * (t₁ : ℝ) ≤ 2 * τ ^ genAvgC₁ * X := by
        calc (p₁ : ℝ) * (t₁ : ℝ)
            ≤ (2 * Y₁) * ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁) := by
              gcongr; exact ht₁_T.trans hT₁_le
          _ = 2 * (τ / (k : ℝ)) ^ genAvgC₁ * X := by field_simp [hY₁_pos.ne']
          _ ≤ 2 * τ ^ genAvgC₁ * X := by
              gcongr; exact div_le_self hτ0.le hk_ge1
      have hpt₂ : (p₂ : ℝ) * (t₂ : ℝ) ≤ 2 * τ ^ genAvgC₁ * X := by
        calc (p₂ : ℝ) * (t₂ : ℝ)
            ≤ (2 * Y₂) * ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂) := by
              gcongr; exact ht₂_T.trans hT₂_le
          _ = 2 * (τ / (k : ℝ)) ^ genAvgC₁ * X := by field_simp [hY₂_pos.ne']
          _ ≤ 2 * τ ^ genAvgC₁ * X := by
              gcongr; exact div_le_self hτ0.le hk_ge1
      have hhx_le : (h_x.natAbs : ℝ) ≤ 4 * τ ^ genAvgC₁ * X := by
        have hnat_eq : (h_x.natAbs : ℝ) = |(h_x : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hnn : 0 ≤ (p₁ : ℝ) * (t₁ : ℝ) + (p₂ : ℝ) * (t₂ : ℝ) := by positivity
        rw [hnat_eq]; dsimp [h_x]; push_cast; rw [abs_of_nonneg hnn]
        linarith only [hpt₁, hpt₂]
      have hcard_lo := half_le_card_dyadicInterval hX2
      have h16τ : 16 * τ ^ genAvgC₁ ≤ τ / 4 := by
        have hτ1 : τ ≤ 1 := hτ_lt_τ₀.le.trans (genAvgTau0_bounds.2.1.le.trans (by norm_num))
        have hτ_64 : genAvgTau0 ≤ 1 / 64 := by
          calc genAvgTau0 ≤ (1 / 600 : ℝ) * (16 : ℝ) ^ (-combinedExpA) :=
                genAvgTau0_bounds.2.2.2
            _ ≤ (1 / 600 : ℝ) * (16 : ℝ) ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by linarith only [one_le_combinedExpA]))
                  (by norm_num)
            _ ≤ 1 / 64 := by norm_num
        have hpow_sub : τ ^ (genAvgC₁ - 1) ≤ τ := by
          have hge1 : 1 ≤ genAvgC₁ - 1 := by have := genAvgC₁_ge_six; omega
          calc τ ^ (genAvgC₁ - 1) ≤ τ ^ 1 := pow_le_pow_of_le_one hτ0.le hτ1 hge1
            _ = τ := pow_one τ
        calc 16 * τ ^ genAvgC₁ = 16 * τ ^ (genAvgC₁ - 1 + 1) := by congr 2
          _ = 16 * τ ^ (genAvgC₁ - 1) * τ := by rw [pow_succ]; ring
          _ ≤ 16 * genAvgTau0 * τ := by
              gcongr; exact hpow_sub.trans hτ_lt_τ₀.le
          _ ≤ 16 * (1 / 64 : ℝ) * τ := by gcongr
          _ = τ / 4 := by ring
      calc 2 * (h_x.natAbs : ℝ) / ((dyadicInterval X).card : ℝ)
          ≤ 2 * (4 * τ ^ genAvgC₁ * X) / (X / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by linarith only [hX2]) hcard_lo
        _ = 16 * τ ^ genAvgC₁ := by field_simp [hX_pos.ne']; norm_num
        _ ≤ τ / 4 := h16τ
    linarith only [hI_err, hx_err]
  have hbox := normalized_to_box_diffOp hne₁ hne₂ hI_lt hT₁_1 hT₂_1 (by linarith only [hX2])
    hf₁ hψ₁_bdd hτ0.le hshift_bd hτ_le_L
  have hP'₂_exp : P'₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) :=
    hP'₂_lt.trans (_hP₁_lt.trans hP₂_lt)
  have hS₁_dioph := almostPrimeSubblock_isDiophantine hk1 hk_log U₀_crit hU_crit hcrit
    hP'₁ hP'₂_exp hab_rng ha64 hab4 hdisj hj₁ hpts₁
  have hS₂_dioph := almostPrimeSubblock_isDiophantine hk1 hk_log U₀_crit hU_crit hcrit
    hP'₁ hP'₂_exp hab_rng ha64 hab4 hdisj hj₂ hpts₂
  let δ_in : ℝ := (τ / 2) ^ 4
  have hδ_in_pos : 0 < δ_in := by dsimp [δ_in]; positivity
  have hδ_in_le : δ_in ≤ concatDelta0 := by
    have hτ1 : τ ≤ 1 := hτ_lt_τ₀.le.trans (genAvgTau0_bounds.2.1.le.trans (by norm_num))
    calc (τ / 2) ^ 4 ≤ τ ^ 4 := by gcongr; linarith only [hτ0]
      _ ≤ τ ^ 1 := pow_le_pow_of_le_one hτ0.le hτ1 (by omega)
      _ = τ := pow_one τ
      _ ≤ genAvgTau0 := hτ_lt_τ₀.le
      _ ≤ concatDelta0 := genAvgTau0_bounds.2.2.1
  have hY₁_concat : ((k : ℝ) / δ_in) ^ combinedExpA ≤ Y₁ :=
    hY_lb hk_log hU_Y hP'₁ hY₁_lo hP₂_lt hX_hi hX2 τ hτ_log
  have hY₂_concat : ((k : ℝ) / δ_in) ^ combinedExpA ≤ Y₂ :=
    hY_lb hk_log hU_Y hP'₁ hY₂_lo hP₂_lt hX_hi hX2 τ hτ_log
  have hpow_concat := tau_div_k_pow_le_concat_pow hτ0 hτ_lt_τ₀.le hk1
  have hdin_k_nn : 0 ≤ (δ_in / (k : ℝ)) ^ combinedExpA :=
    Real.rpow_nonneg (div_nonneg hδ_in_pos.le (Nat.cast_nonneg k)) _
  have hTD₁_le : (T₁ : ℝ) * Y₁ ≤ (δ_in / (k : ℝ)) ^ combinedExpA * X := by
    calc (T₁ : ℝ) * Y₁
        ≤ ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁) * Y₁ := by gcongr
      _ = (τ / (k : ℝ)) ^ genAvgC₁ * X := by field_simp [hY₁_pos.ne']
      _ ≤ ((1 / 2 : ℝ) * (δ_in / (k : ℝ)) ^ combinedExpA) * X := by gcongr
      _ ≤ (δ_in / (k : ℝ)) ^ combinedExpA * X := by nlinarith only [hX_pos, hdin_k_nn]
  have hTD₂_le : (T₂ : ℝ) * Y₂ ≤ (δ_in / (k : ℝ)) ^ combinedExpA * X := by
    calc (T₂ : ℝ) * Y₂
        ≤ ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂) * Y₂ := by gcongr
      _ = (τ / (k : ℝ)) ^ genAvgC₁ * X := by field_simp [hY₂_pos.ne']
      _ ≤ ((1 / 2 : ℝ) * (δ_in / (k : ℝ)) ^ combinedExpA) * X := by gcongr
      _ ≤ (δ_in / (k : ℝ)) ^ combinedExpA * X := by nlinarith only [hX_pos, hdin_k_nn]
  have hH₁_le : (H : ℝ) ≤ (δ_in / (k : ℝ)) ^ combinedExpA * ((T₁ : ℝ) * Y₁) := by
    have hTY₁_lb : (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X) ≤ (T₁ : ℝ) * Y₁ := by
      calc (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X)
          = ((1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₁)) * Y₁ := by
            field_simp [hY₁_pos.ne']
        _ ≤ (T₁ : ℝ) * Y₁ := by gcongr
    have hTY₁_ub : (τ / (k : ℝ)) ^ genAvgC₁ * X ≤ 2 * ((T₁ : ℝ) * Y₁) := by
      linarith only [hTY₁_lb]
    calc (H : ℝ) ≤ (τ / (k : ℝ)) ^ (2 * genAvgC₁) * X := hH_le
      _ = (τ / (k : ℝ)) ^ genAvgC₁ * ((τ / (k : ℝ)) ^ genAvgC₁ * X) := by
          rw [two_mul, pow_add]; ring
      _ ≤ ((1 / 2 : ℝ) * (δ_in / (k : ℝ)) ^ combinedExpA) * (2 * ((T₁ : ℝ) * Y₁)) :=
          mul_le_mul hpow_concat hTY₁_ub (by positivity) (by positivity)
      _ = (δ_in / (k : ℝ)) ^ combinedExpA * ((T₁ : ℝ) * Y₁) := by ring
  have hH₂_le : (H : ℝ) ≤ (δ_in / (k : ℝ)) ^ combinedExpA * ((T₂ : ℝ) * Y₂) := by
    have hTY₂_lb : (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X) ≤ (T₂ : ℝ) * Y₂ := by
      calc (1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X)
          = ((1 / 2 : ℝ) * ((τ / (k : ℝ)) ^ genAvgC₁ * X / Y₂)) * Y₂ := by
            field_simp [hY₂_pos.ne']
        _ ≤ (T₂ : ℝ) * Y₂ := by gcongr
    have hTY₂_ub : (τ / (k : ℝ)) ^ genAvgC₁ * X ≤ 2 * ((T₂ : ℝ) * Y₂) := by
      linarith only [hTY₂_lb]
    calc (H : ℝ) ≤ (τ / (k : ℝ)) ^ (2 * genAvgC₁) * X := hH_le
      _ = (τ / (k : ℝ)) ^ genAvgC₁ * ((τ / (k : ℝ)) ^ genAvgC₁ * X) := by
          rw [two_mul, pow_add]; ring
      _ ≤ ((1 / 2 : ℝ) * (δ_in / (k : ℝ)) ^ combinedExpA) * (2 * ((T₂ : ℝ) * Y₂)) :=
          mul_le_mul hpow_concat hTY₂_ub (by positivity) (by positivity)
      _ = (δ_in / (k : ℝ)) ^ combinedExpA * ((T₂ : ℝ) * Y₂) := by ring
  have hgp := concat_box_to_fourier hδ_in_pos hδ_in_le hk_ge1 hY₁_ge1 hY₂_ge1 hX2
    hT₁_1 hT₂_1 hH_1 hS₁_dioph hS₂_dioph hS₁_diam hS₂_diam hY₁_concat hY₂_concat
    hT₁_ge hT₂_ge hTD₁_le hTD₂_le hH₁_le hH₂_le hψ₁_bdd hψ₁_supp hbox
  have hfourier_lb := (fourier_lower_of_concat_box hX2 hk1 hτ0 hτ_lt_τ₀.le hH_half).trans hgp
  have hτ_contr : τ ≤ (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ₁) ^ c := by
    have hrpow_c : ((τ / (k : ℝ)) ^ (4 * genAvgC₁) * X) ^ c ≤
        (complexDyadicFourierSup X ψ₁) ^ c :=
      Real.rpow_le_rpow
        (mul_nonneg (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg k)) _) hX_pos.le)
        hfourier_lb hc0.le
    have hpow_eq : ((τ / (k : ℝ)) ^ (4 * genAvgC₁) * X) ^ c = (τ / (k : ℝ)) * X ^ c := by
      have hc_mul : ((4 * genAvgC₁ : ℕ) : ℝ) * c = 1 := by
        dsimp [c]; push_cast; field_simp [(by positivity : (genAvgC₁ : ℝ) ≠ 0)]
      rw [Real.mul_rpow (pow_nonneg (div_nonneg hτ0.le (Nat.cast_nonneg k)) _) hX_pos.le,
        ← Real.rpow_natCast (τ / (k : ℝ)) (4 * genAvgC₁),
        ← Real.rpow_mul (div_nonneg hτ0.le (Nat.cast_nonneg k)), hc_mul, Real.rpow_one]
    rw [hpow_eq] at hrpow_c
    have hk_pos : (0 : ℝ) < k := by positivity
    have hXc_pos : 0 < X ^ c := Real.rpow_pos_of_pos hX_pos c
    calc τ = ((k : ℝ) / X ^ c) * ((τ / (k : ℝ)) * X ^ c) := by
          field_simp [hk_pos.ne', hXc_pos.ne']
      _ ≤ (k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ₁) ^ c :=
          mul_le_mul_of_nonneg_left hrpow_c (div_nonneg (Nat.cast_nonneg k) hXc_pos.le)
  have hlog_pos : 0 < (Real.log X) ^ (-(C₂ : ℝ)) := Real.rpow_pos_of_pos hlogX_pos _
  exact absurd (lt_of_le_of_lt hτ_contr (lt_add_of_pos_right _ hlog_pos)) (lt_irrefl τ)

/-- Claim `\label{gen-avg-tau}` (Fourier-supremum bound): there exist absolute constants
$C_1 \in \mathbb{N}$ ($1 \le C_1$) and $C_\tau > 0$ such that with $c = 1 / (4 C_1)$, for every
$C_2 \ge 1$ and sufficiently small $\delta$, the subblock average of correlation norms is bounded by
$C_\tau \bigl(\frac{k}{X^c} \|\widehat{\psi}\|_\infty^c M^{1-c} + (\log X)^{-C_2} M\bigr)$. -/
theorem claim_gen_avg_fourier :
    ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∃ C_τ > (0 : ℝ),
      let c : ℝ := 1 / (4 * (C₁ : ℝ))
      0 < c ∧ c < 1 ∧
        ∀ C₂ : ℕ, 1 ≤ C₂ →
          ∃ δ₀ > (0 : ℝ), δ₀ < 1 / 2 ∧
            ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ} {a b j₁ j₂ : Fin k → ℕ}
              {a_I b_I : ℕ} {f₁ ψ : ℤ → ℂ} {M : ℝ},
              0 < δ → δ ≤ δ₀ →
              1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
              1 / δ ≤ Real.log (Real.log (N : ℝ)) →
              (k : ℝ) ≤ δ ^ (-10 : ℤ) →
              Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
              P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
              P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
              P'₂ ^ 10 ≤ P₁ →
              1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
              P₁ ≤ X → X ≤ P₂ →
              (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
              (∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ) →
              Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
              (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
              (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
              (almostPrimeSubblock a b j₁).Nonempty →
              (almostPrimeSubblock a b j₂).Nonempty →
              (∀ p ∈ almostPrimeSubblock a b j₁, (p : ℝ) ≤ P'₂) →
              (∀ p ∈ almostPrimeSubblock a b j₂, (p : ℝ) ≤ P'₂) →
              Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) →
              a_I < b_I →
              IsOneBounded f₁ →
              0 ≤ M →
              (∀ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖ ≤ M) →
              (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
                unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
                  (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I)
                    (fun n ↦ f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                      starRingEnd ℂ
                        (f₁ ((n : ℤ) * (p₁ : ℤ) +
                          (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re ≤
                C_τ * ((k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ) ^ c * M ^ (1 - c) +
                  (Real.log X) ^ (-(C₂ : ℝ)) * M) := by
  have hc0 : 0 < 1 / (4 * (genAvgC₁ : ℝ)) := by
    have : 1 ≤ genAvgC₁ := one_le_genAvgC₁
    positivity
  have hc1 : 1 / (4 * (genAvgC₁ : ℝ)) < 1 := by
    have : (1 : ℝ) ≤ (genAvgC₁ : ℝ) := by exact_mod_cast one_le_genAvgC₁
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨genAvgC₁, one_le_genAvgC₁, genAvgCTau, genAvgCTau_pos, hc0, hc1,
    fun C₂ hC₂ ↦ claim_gen_avg_fourier_spec C₂ hC₂⟩

/-! ### 4. Refutation of Case 1 (`eq306e`) via `lem4point3` and Claim `gen-avg-tau` -/

/-- General refutation of `\label{eq306e}` from any Fourier-bound estimate of Claim
`\label{gen-avg-tau}` shape with parameters $(C_1, C_\tau)$ and a `\label{lem4point3}`
decomposition $\tilde{\Lambda} - \Lambda_{\mathrm{per}} = \sum_i g_i + h$ at modulus
$Q = \lfloor \delta^{-C_2} \rfloor$. -/
theorem refute_eq306e_of_fourier {C₁ : ℕ} (hC₁ : 1 ≤ C₁) {C_τ c_306e C_h C_ginf B_ginf C_ghat : ℝ}
    (hC_τ : 0 < C_τ) (hc306 : 0 < c_306e) (hC_h : 0 < C_h) (hC_ginf : 0 < C_ginf)
    (_hB_ginf : 0 < B_ginf) (hC_ghat : 0 < C_ghat) (C₂ : ℕ)
    (hC₂ : max (Nat.ceil B_ginf + 1) (208 * C₁) ≤ C₂)
    {δ₀_f : ℝ} (hδ₀_f_pos : 0 < δ₀_f)
    (hclaim : ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ} {a b j₁ j₂ : Fin k → ℕ}
      {a_I b_I : ℕ} {f₁ ψ : ℤ → ℂ} {M : ℝ},
      0 < δ → δ ≤ δ₀_f →
      1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
      1 / δ ≤ Real.log (Real.log (N : ℝ)) →
      (k : ℝ) ≤ δ ^ (-10 : ℤ) →
      Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
      P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
      P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      P'₂ ^ 10 ≤ P₁ →
      1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      P₁ ≤ X → X ≤ P₂ →
      (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
      (∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ) →
      Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
      (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
      (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
      (almostPrimeSubblock a b j₁).Nonempty →
      (almostPrimeSubblock a b j₂).Nonempty →
      (∀ p ∈ almostPrimeSubblock a b j₁, (p : ℝ) ≤ P'₂) →
      (∀ p ∈ almostPrimeSubblock a b j₂, (p : ℝ) ≤ P'₂) →
      Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) →
      a_I < b_I →
      IsOneBounded f₁ →
      0 ≤ M →
      (∀ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖ ≤ M) →
      let c : ℝ := 1 / (4 * (C₁ : ℝ))
      (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
        unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
          (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I)
            (fun n ↦ f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re ≤
        C_τ * ((k : ℝ) / X ^ c * (complexDyadicFourierSup X ψ) ^ c * M ^ (1 - c) +
          (Real.log X) ^ (-(C₂ : ℝ)) * M)) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ} {a b j₁ j₂ : Fin k → ℕ}
        {a_I b_I : ℕ} {f₁ : ℤ → ℂ} {tildeLam lamPer h : ℤ → ℝ} {m : ℕ}
        {g : Fin m → ℤ → ℝ},
        0 < δ → δ ≤ δ₀ →
        1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P₁ ≤ X → X ≤ P₂ →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
        (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
        (almostPrimeSubblock a b j₁).Nonempty →
        (almostPrimeSubblock a b j₂).Nonempty →
        (∀ p ∈ almostPrimeSubblock a b j₁, (p : ℝ) ≤ P'₂) →
        (∀ p ∈ almostPrimeSubblock a b j₂, (p : ℝ) ≤ P'₂) →
        Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) →
        a_I < b_I →
        IsOneBounded f₁ →
        (let c : ℝ := 1 / (4 * (C₁ : ℝ))
         let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
         (∀ i : Fin m, BddAbove (Set.range fun n : ℤ ↦ |g i n|)) →
         (∀ x ∈ dyadicInterval X,
           tildeLam (x : ℤ) - lamPer (x : ℤ) = (∑ i : Fin m, g i (x : ℤ)) + h (x : ℤ)) →
         ((unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re ≤
           C_h * (Q : ℝ)⁻¹) →
         ((∑ i : Fin m, supNormZ (g i)) ≤ C_ginf * (Real.log X) ^ B_ginf) →
         ((∑ i : Fin m, (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) ≤
           C_ghat * X ^ c * (Q : ℝ) ^ (-c / 4)) →
         c_306e * δ ^ 2 ≤
           (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
             unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
               (‖unifAvg (dyadicInterval X) (fun x ↦
                 ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) *
                   unifAvg (Finset.Ico a_I b_I) (fun n ↦
                     f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                       starRingEnd ℂ
                         (f₁ ((n : ℤ) * (p₁ : ℤ) +
                           (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re →
         False) := by
  obtain ⟨δ_q, hδ_q0, hδ_q_half, hQ_logx⟩ := q_le_log_x C₂
  let K_err : ℝ := 2 * C_h + 2 * C_τ * C_ghat + 2 * C_τ * C_ginf
  have hK_pos : 0 < K_err := by dsimp [K_err]; positivity
  let δ₀ : ℝ := min δ₀_f (min δ_q (min (1 / 3 : ℝ) (c_306e / (2 * K_err))))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀_f_pos (lt_min hδ_q0 (lt_min (by norm_num) (by positivity)))
  have hδ₀_half : δ₀ < 1 / 2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by norm_num)
  refine ⟨δ₀, hδ₀_pos, hδ₀_half, ?_⟩
  intro δ N k lam P₁ P₂ P'₁ P'₂ X a b j₁ j₂ a_I b_I f₁ tildeLam lamPer h m g
    hδ0 hδ hk1 hk_log hinvδ hk_δ hP'₁ hP'₁_lt hP'₂_lt hP₁_lt hP₂_lt hP'₂_10
    hlam1 hlam_hi hX_lo hX_hi hab_rng hab_step hdisj hj₁ hj₂ hne₁ hne₂ hle₁ hle₂
    hI_len hI_lt hf₁ c Q hbdd_g hdecomp hh_avg hginf_sum hghat_sum heq306e
  have hδ_f : δ ≤ δ₀_f := hδ.trans (min_le_left _ _)
  have hδ_q : δ ≤ δ_q := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_third : δ ≤ 1 / 3 :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_err : δ ≤ c_306e / (2 * K_err) :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ 1 := hδ_third.trans (by norm_num)
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by
    have h1 : (1 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
    dsimp [c]; rw [div_lt_one (by positivity)]; linarith only [h1]
  have hC₂_208 : 208 * C₁ ≤ C₂ := (le_max_right _ _).trans hC₂
  have hC₂_ceil : Nat.ceil B_ginf + 1 ≤ C₂ := (le_max_left _ _).trans hC₂
  have hC₂_ge3 : 3 ≤ C₂ := by omega
  have hQ_logX : (Q : ℝ) ≤ Real.log X :=
    hQ_logx hδ0 hδ_q hinvδ hP'₁ hP'₁_lt hP'₂_lt hX_lo
  have hδ_neg_ge2 : 2 ≤ δ ^ (-(C₂ : ℝ)) := by
    have h1 : (3 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ0]; exact hδ_third.trans_eq (one_div 3)
    have h2 : δ ^ (-(C₂ : ℝ)) = (δ⁻¹) ^ C₂ := by
      rw [Real.rpow_neg hδ0.le, Real.rpow_natCast, inv_pow]
    rw [h2]
    calc (2 : ℝ) ≤ 3 ^ (1 : ℕ) := by norm_num
      _ ≤ 3 ^ C₂ := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (δ⁻¹) ^ C₂ := pow_le_pow_left₀ (by norm_num) h1 C₂
  have hQ_ge2 : 2 ≤ Q := Nat.le_floor hδ_neg_ge2
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_half : (1 / 2 : ℝ) * δ ^ (-(C₂ : ℝ)) ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ ^ (-(C₂ : ℝ)))
    change _ < (Q : ℝ) + 1 at hlt; linarith only [hδ_neg_ge2, hlt]
  have hQ_inv_le : (Q : ℝ)⁻¹ ≤ 2 * δ ^ 3 := by
    have h1 : (Q : ℝ)⁻¹ ≤ ((1 / 2 : ℝ) * δ ^ (-(C₂ : ℝ)))⁻¹ := inv_anti₀ (by positivity) hQ_half
    have h2 : ((1 / 2 : ℝ) * δ ^ (-(C₂ : ℝ)))⁻¹ = 2 * δ ^ C₂ := by
      rw [mul_inv, Real.rpow_neg hδ0.le, Real.rpow_natCast, inv_inv]; norm_num
    have h3 : δ ^ C₂ ≤ δ ^ 3 := pow_le_pow_of_le_one hδ0.le hδ1 hC₂_ge3
    linarith only [h1, h2, h3]
  have hX_ge2 : 2 ≤ X := by
    have h3_inv : (3 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; linarith only [hδ_third]
    have hloglogN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith only [h3_inv, hinvδ]
    have hP'₁_ge2 : 2 ≤ P'₁ :=
      (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        ((Real.exp_le_exp.mpr (Real.one_le_exp (Real.rpow_nonneg hloglogN_nn _))).trans hP'₁)
    linarith only [hP'₁_ge2, hP'₁_lt, hP'₂_lt, hX_lo]
  have hX_pos : 0 < X := by linarith only [hX_ge2]
  have hlogX_ge2 : 2 ≤ Real.log X := (by exact_mod_cast hQ_ge2 : (2 : ℝ) ≤ Q).trans hQ_logX
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_ge2]
  let S₁ := almostPrimeSubblock a b j₁
  let S₂ := almostPrimeSubblock a b j₂
  let E_fn : (ℤ → ℂ) → ℝ := fun φ ↦
    (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
      (‖unifAvg (dyadicInterval X) (fun x ↦ φ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ
            (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re
  have htri : E_fn (fun z ↦ ((tildeLam z - lamPer z : ℝ) : ℂ)) ≤
      (∑ i : Fin m, E_fn (fun z ↦ (g i z : ℂ))) + E_fn (fun z ↦ (h z : ℂ)) := by
    have hpt : ∀ p₁ p₂ : ℕ,
        ‖unifAvg (dyadicInterval X) (fun x ↦
          ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) *
            unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ ≤
        (∑ i : Fin m, ‖unifAvg (dyadicInterval X) (fun x ↦
          (g i (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖) +
        ‖unifAvg (dyadicInterval X) (fun x ↦
          (h (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ := fun p₁ p₂ ↦ by
      have havg_split :
          unifAvg (dyadicInterval X) (fun x ↦
            ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) *
              unifAvg (Finset.Ico a_I b_I) (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ
                    (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) =
          (∑ i : Fin m, unifAvg (dyadicInterval X) (fun x ↦
            (g i (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))) +
          unifAvg (dyadicInterval X) (fun x ↦
            (h (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) := by
        rw [← unifAvg_sum_eq, ← unifAvg_add_eq, unifAvg_def, unifAvg_def]
        congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hdecomp x hx]; push_cast; rw [add_mul, Finset.sum_mul]
      rw [havg_split]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le Finset.univ _) le_rfl)
    have hS₂_le : ∀ p₁ : ℕ,
        (unifAvg S₂ (fun p₂ ↦
          (‖unifAvg (dyadicInterval X) (fun x ↦
            ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) *
              unifAvg (Finset.Ico a_I b_I) (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ
                    (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re ≤
        (∑ i : Fin m, (unifAvg S₂ (fun p₂ ↦
          (‖unifAvg (dyadicInterval X) (fun x ↦
            (g i (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re) +
        (unifAvg S₂ (fun p₂ ↦
          (‖unifAvg (dyadicInterval X) (fun x ↦
            (h (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re :=
      fun p₁ ↦ by
        have hmono := unifAvg_re_mono S₂ fun p₂ _ ↦ hpt p₁ p₂
        have hrew : (unifAvg S₂ (fun p₂ ↦ (((∑ i : Fin m, ‖unifAvg (dyadicInterval X) (fun x ↦
              (g i (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ
                    (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖) +
            ‖unifAvg (dyadicInterval X) (fun x ↦
              (h (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ
                    (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℝ) : ℂ))).re =
            (∑ i : Fin m, (unifAvg S₂ (fun p₂ ↦
              (‖unifAvg (dyadicInterval X) (fun x ↦
                (g i (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
                  f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                    starRingEnd ℂ
                      (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re) +
            (unifAvg S₂ (fun p₂ ↦
              (‖unifAvg (dyadicInterval X) (fun x ↦
                (h (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
                  f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                    starRingEnd ℂ
                      (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re := by
          simp_rw [Complex.ofReal_add, Complex.ofReal_sum]
          rw [unifAvg_add_eq, unifAvg_sum_eq, Complex.add_re, Complex.re_sum]
        exact hmono.trans_eq hrew
    have houter : E_fn (fun z ↦ ((tildeLam z - lamPer z : ℝ) : ℂ)) ≤
        (unifAvg S₁ (fun p₁ ↦ (((∑ i : Fin m, (unifAvg S₂ (fun p₂ ↦
          (‖unifAvg (dyadicInterval X) (fun x ↦
            (g i (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re) +
          (unifAvg S₂ (fun p₂ ↦
            (‖unifAvg (dyadicInterval X) (fun x ↦
              (h (x : ℤ) : ℂ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ
                    (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ :
                      ℂ))).re : ℝ) : ℂ))).re := by
      dsimp only [E_fn]
      rw [unifAvg_re_eq, unifAvg_ofReal_re]
      gcongr with p₁ _; exact hS₂_le p₁
    refine houter.trans_eq ?_
    simp_rw [Complex.ofReal_add, Complex.ofReal_sum]
    rw [unifAvg_add_eq, unifAvg_sum_eq, Complex.add_re, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [E_fn]; rw [unifAvg_ofReal_re, unifAvg_re_eq]
    · dsimp only [E_fn]; rw [unifAvg_ofReal_re, unifAvg_re_eq]
  have hh_bd : E_fn (fun z ↦ (h z : ℂ)) ≤ 2 * C_h * δ ^ 3 := by
    have h1 := claim_gen_avg_l1 S₁ S₂ (Finset.Ico a_I b_I) X lam f₁ (fun z ↦ (h z : ℂ)) hf₁
    have h2 : (unifAvg (dyadicInterval X) (fun x ↦ (‖(h (x : ℤ) : ℂ)‖ : ℂ))).re =
        (unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re := by
      simp_rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h2] at h1
    calc E_fn (fun z ↦ (h z : ℂ)) ≤ C_h * (Q : ℝ)⁻¹ := h1.trans hh_avg
      _ ≤ C_h * (2 * δ ^ 3) := mul_le_mul_of_nonneg_left hQ_inv_le hC_h.le
      _ = 2 * C_h * δ ^ 3 := by ring
  have hg_each : ∀ i : Fin m, E_fn (fun z ↦ (g i z : ℂ)) ≤
      C_τ * ((k : ℝ) / X ^ c * (dyadicFourierSup X (g i)) ^ c *
          (supNormZ (g i)) ^ (1 - c) +
        (Real.log X) ^ (-(C₂ : ℝ)) * supNormZ (g i)) := fun i ↦ by
    have hM_nn : 0 ≤ supNormZ (g i) := supNormZ_nonneg _
    have hM_bd : ∀ x ∈ dyadicInterval X, ‖(g i (x : ℤ) : ℂ)‖ ≤ supNormZ (g i) := fun x _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le_supNormZ (hbdd_g i) (x : ℤ)
    have hfourier_i := hclaim (ψ := fun z ↦ (g i z : ℂ)) hδ0 hδ_f hk1 hk_log hinvδ hk_δ hP'₁
      hP'₁_lt hP'₂_lt hP₁_lt hP₂_lt hP'₂_10 hlam1 hlam_hi hX_lo hX_hi hab_rng hab_step hdisj
      hj₁ hj₂ hne₁ hne₂ hle₁ hle₂ hI_len hI_lt hf₁ hM_nn hM_bd
    have hfc : (complexDyadicFourierSup X (fun z ↦ (g i z : ℂ))) ^ c ≤
        (dyadicFourierSup X (g i)) ^ c :=
      Real.rpow_le_rpow (complexDyadicFourierSup_nonneg _ _)
        (complexDyadicFourierSup_ofReal_le X (g i)) hc0.le
    refine hfourier_i.trans ?_
    gcongr
  have hg_sum_bd : (∑ i : Fin m, E_fn (fun z ↦ (g i z : ℂ))) ≤
      (2 * C_τ * C_ghat + 2 * C_τ * C_ginf) * δ ^ 3 := by
    have hXc_pos : 0 < X ^ c := Real.rpow_pos_of_pos hX_pos c
    have h1 : (∑ i : Fin m, E_fn (fun z ↦ (g i z : ℂ))) ≤
        C_τ * ((k : ℝ) / X ^ c *
          (∑ i : Fin m, (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) +
          (Real.log X) ^ (-(C₂ : ℝ)) * (∑ i : Fin m, supNormZ (g i))) := by
      calc (∑ i : Fin m, E_fn (fun z ↦ (g i z : ℂ)))
          ≤ ∑ i : Fin m, C_τ * ((k : ℝ) / X ^ c * (dyadicFourierSup X (g i)) ^ c *
              (supNormZ (g i)) ^ (1 - c) +
            (Real.log X) ^ (-(C₂ : ℝ)) * supNormZ (g i)) :=
              Finset.sum_le_sum fun i _ ↦ hg_each i
        _ = C_τ * ((k : ℝ) / X ^ c *
              (∑ i : Fin m, (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) +
              (Real.log X) ^ (-(C₂ : ℝ)) * (∑ i : Fin m, supNormZ (g i))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (k : ℝ) / X ^ c *
          (∑ i : Fin m, (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) ≤
        2 * C_ghat * δ ^ 3 := by
      have hk_r : (k : ℝ) ≤ δ ^ (-10 : ℝ) := by
        calc (k : ℝ) ≤ δ ^ (-10 : ℤ) := hk_δ
          _ = δ ^ ((-10 : ℤ) : ℝ) := (Real.rpow_intCast δ (-10)).symm
          _ = δ ^ (-10 : ℝ) := by norm_num
      have hQ_rpow : (Q : ℝ) ^ (-c / 4) ≤ 2 * δ ^ ((C₂ : ℝ) * c / 4) := by
        have h1' : (Q : ℝ) ^ (-c / 4) ≤ ((1 / 2 : ℝ) * δ ^ (-(C₂ : ℝ))) ^ (-c / 4) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQ_half (by linarith only [hc0])
        have h2' : ((1 / 2 : ℝ) * δ ^ (-(C₂ : ℝ))) ^ (-c / 4) =
            (2 : ℝ) ^ (c / 4) * δ ^ ((C₂ : ℝ) * c / 4) := by
          rw [Real.mul_rpow (by positivity) (by positivity), one_div,
            ← Real.rpow_mul hδ0.le, ← Real.rpow_neg_one (2 : ℝ),
            ← Real.rpow_mul (by norm_num)]
          congr 2 <;> ring
        have h3' : (2 : ℝ) ^ (c / 4) ≤ 2 := by
          calc (2 : ℝ) ^ (c / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc1])
            _ = 2 := Real.rpow_one 2
        rw [h2'] at h1'
        exact h1'.trans (mul_le_mul_of_nonneg_right h3' (by positivity))
      have hkQ_le : (k : ℝ) * (Q : ℝ) ^ (-c / 4) ≤ 2 * δ ^ 3 := by
        have hexp_ge3 : (3 : ℝ) ≤ -10 + (C₂ : ℝ) * c / 4 := by
          have hc_eq : (16 : ℝ) * (C₁ : ℝ) * c = 4 := by
            dsimp [c]; field_simp [(by positivity : (C₁ : ℝ) ≠ 0)]; norm_num
          have hC₂_r : 208 * (C₁ : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC₂_208
          have h13 : (13 : ℝ) ≤ (C₂ : ℝ) * c / 4 := by
            calc (13 : ℝ) = (208 * (C₁ : ℝ)) * c / 4 := by
                  rw [show 208 * (C₁ : ℝ) * c / 4 = 13 * ((16 : ℝ) * (C₁ : ℝ) * c) / 4 by ring,
                    hc_eq]; norm_num
              _ ≤ (C₂ : ℝ) * c / 4 := by gcongr
          linarith only [h13]
        calc (k : ℝ) * (Q : ℝ) ^ (-c / 4)
            ≤ δ ^ (-10 : ℝ) * (2 * δ ^ ((C₂ : ℝ) * c / 4)) := by gcongr
          _ = 2 * δ ^ (-10 + (C₂ : ℝ) * c / 4) := by
              rw [mul_left_comm, ← Real.rpow_add hδ0]
          _ ≤ 2 * δ ^ (3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hexp_ge3)
                (by norm_num)
          _ = 2 * δ ^ 3 := by norm_num
      calc (k : ℝ) / X ^ c *
            (∑ i : Fin m, (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c))
          ≤ (k : ℝ) / X ^ c * (C_ghat * X ^ c * (Q : ℝ) ^ (-c / 4)) := by gcongr
        _ = C_ghat * ((k : ℝ) * (Q : ℝ) ^ (-c / 4)) := by field_simp [hXc_pos.ne']
        _ ≤ C_ghat * (2 * δ ^ 3) := by gcongr
        _ = 2 * C_ghat * δ ^ 3 := by ring
    have h3 : (Real.log X) ^ (-(C₂ : ℝ)) * (∑ i : Fin m, supNormZ (g i)) ≤
        2 * C_ginf * δ ^ 3 := by
      have hexp_le_neg1 : B_ginf - (C₂ : ℝ) ≤ -1 := by
        have hceil : B_ginf ≤ (Nat.ceil B_ginf : ℝ) := Nat.le_ceil B_ginf
        have hC₂_r : (Nat.ceil B_ginf : ℝ) + 1 ≤ (C₂ : ℝ) := by exact_mod_cast hC₂_ceil
        linarith only [hceil, hC₂_r]
      have hlog_pow : (Real.log X) ^ (B_ginf - (C₂ : ℝ)) ≤ (Q : ℝ)⁻¹ := by
        calc (Real.log X) ^ (B_ginf - (C₂ : ℝ))
            ≤ (Real.log X) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) hexp_le_neg1
          _ = (Real.log X)⁻¹ := Real.rpow_neg_one _
          _ ≤ (Q : ℝ)⁻¹ := inv_anti₀ hQ_pos hQ_logX
      calc (Real.log X) ^ (-(C₂ : ℝ)) * (∑ i : Fin m, supNormZ (g i))
          ≤ (Real.log X) ^ (-(C₂ : ℝ)) * (C_ginf * (Real.log X) ^ B_ginf) := by gcongr
        _ = C_ginf * (Real.log X) ^ (B_ginf - (C₂ : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hlogX_pos]; congr 2; ring
        _ ≤ C_ginf * (Q : ℝ)⁻¹ := by gcongr
        _ ≤ C_ginf * (2 * δ ^ 3) := by gcongr
        _ = 2 * C_ginf * δ ^ 3 := by ring
    calc (∑ i : Fin m, E_fn (fun z ↦ (g i z : ℂ)))
        ≤ C_τ * (2 * C_ghat * δ ^ 3 + 2 * C_ginf * δ ^ 3) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC_τ.le)
      _ = (2 * C_τ * C_ghat + 2 * C_τ * C_ginf) * δ ^ 3 := by ring
  have hE_lt : E_fn (fun z ↦ ((tildeLam z - lamPer z : ℝ) : ℂ)) < c_306e * δ ^ 2 := by
    have hKδ : K_err * δ < c_306e := by
      calc K_err * δ ≤ K_err * (c_306e / (2 * K_err)) := by gcongr
        _ = c_306e / 2 := by field_simp [hK_pos.ne']
        _ < c_306e := by linarith only [hc306]
    calc E_fn (fun z ↦ ((tildeLam z - lamPer z : ℝ) : ℂ))
        ≤ (∑ i : Fin m, E_fn (fun z ↦ (g i z : ℂ))) + E_fn (fun z ↦ (h z : ℂ)) := htri
      _ ≤ (2 * C_τ * C_ghat + 2 * C_τ * C_ginf) * δ ^ 3 + 2 * C_h * δ ^ 3 :=
          add_le_add hg_sum_bd hh_bd
      _ = (K_err * δ) * δ ^ 2 := by dsimp [K_err]; ring
      _ < c_306e * δ ^ 2 := mul_lt_mul_of_pos_right hKδ (sq_pos_of_pos hδ0)
  have hE_ge : c_306e * δ ^ 2 ≤ E_fn (fun z ↦ ((tildeLam z - lamPer z : ℝ) : ℂ)) := heq306e
  exact absurd hE_ge (not_le_of_gt hE_lt)

/-- Refutation of Case 1 (`\label{eq306e}`, lines 621--623) using `claim_gen_avg_l1`,
`claim_gen_avg_fourier_spec`, and the `\label{lem4point3}` decomposition with
$c = 1 / (4 \mathrm{genAvgC}_1)$ and $Q = \lfloor \delta^{-C_2} \rfloor$ for any
$C_2 \ge \max(\lceil B_{g,\infty} \rceil + 1, 208 \mathrm{genAvgC}_1)$. -/
theorem refute_eq306e {c_306e C_h C_ginf B_ginf C_ghat : ℝ} (hc306 : 0 < c_306e)
    (hC_h : 0 < C_h) (hC_ginf : 0 < C_ginf) (hB_ginf : 0 < B_ginf) (hC_ghat : 0 < C_ghat)
    (C₂ : ℕ) (hC₂ : max (Nat.ceil B_ginf + 1) (208 * genAvgC₁) ≤ C₂) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ} {a b j₁ j₂ : Fin k → ℕ}
        {a_I b_I : ℕ} {f₁ : ℤ → ℂ} {tildeLam lamPer h : ℤ → ℝ} {m : ℕ}
        {g : Fin m → ℤ → ℝ},
        0 < δ → δ ≤ δ₀ →
        1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P₁ ≤ X → X ≤ P₂ →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
        (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
        (almostPrimeSubblock a b j₁).Nonempty →
        (almostPrimeSubblock a b j₂).Nonempty →
        (∀ p ∈ almostPrimeSubblock a b j₁, (p : ℝ) ≤ P'₂) →
        (∀ p ∈ almostPrimeSubblock a b j₂, (p : ℝ) ≤ P'₂) →
        Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) →
        a_I < b_I →
        IsOneBounded f₁ →
        (let c : ℝ := 1 / (4 * (genAvgC₁ : ℝ))
         let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
         (∀ i : Fin m, BddAbove (Set.range fun n : ℤ ↦ |g i n|)) →
         (∀ x ∈ dyadicInterval X,
           tildeLam (x : ℤ) - lamPer (x : ℤ) = (∑ i : Fin m, g i (x : ℤ)) + h (x : ℤ)) →
         ((unifAvg (dyadicInterval X) (fun x ↦ ((|h (x : ℤ)| : ℝ) : ℂ))).re ≤
           C_h * (Q : ℝ)⁻¹) →
         ((∑ i : Fin m, supNormZ (g i)) ≤ C_ginf * (Real.log X) ^ B_ginf) →
         ((∑ i : Fin m, (dyadicFourierSup X (g i)) ^ c * (supNormZ (g i)) ^ (1 - c)) ≤
           C_ghat * X ^ c * (Q : ℝ) ^ (-c / 4)) →
         c_306e * δ ^ 2 ≤
           (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
             unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
               (‖unifAvg (dyadicInterval X) (fun x ↦
                 ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) *
                   unifAvg (Finset.Ico a_I b_I) (fun n ↦
                     f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                       starRingEnd ℂ
                         (f₁ ((n : ℤ) * (p₁ : ℤ) +
                           (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re →
         False) := by
  have hC₂_ge1 : 1 ≤ C₂ :=
    (by have := one_le_genAvgC₁; omega : 1 ≤ 208 * genAvgC₁).trans
      ((le_max_right _ _).trans hC₂)
  obtain ⟨δ₀_f, hδ₀_f_pos, _, hclaim⟩ := claim_gen_avg_fourier_spec C₂ hC₂_ge1
  exact refute_eq306e_of_fourier one_le_genAvgC₁ genAvgCTau_pos hc306 hC_h hC_ginf hB_ginf
    hC_ghat C₂ hC₂ hδ₀_f_pos hclaim

end Papers.arxiv_2511_09365
