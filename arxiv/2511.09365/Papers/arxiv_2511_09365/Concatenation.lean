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

public import Papers.arxiv_2511_09365.Diophantine

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

/-!
# Iterated Diophantine Concatenation

This module proves the two-fold iterated uniform Diophantine concatenation lemma for averages of
$\Delta_{s_1(t_1, t_1')} \Delta_{s_2(t_2, t_2')} \psi(n)$ over $(L, L', D_i)$-diophantine sets
$S_i \subseteq [-4D_i, 4D_i]$ under standard Lean axioms, together with a concrete counterexample
documenting the inverted-ratio exponent typo in the printed upper-bound hypotheses.

## Main declarations

* `input_concat_iter_erratum_counterexample`: concrete counterexample demonstrating that if the
  upper-bound hypotheses on $T_i D_i / X$ and $H_i / (T_i D_i)$ use $(L'/\delta)^{C L^2}$ rather
  than $(\delta/L')^{C L^2}$, taking $H_1 = \lfloor (L'/\delta)^{C L^2} T_1 D_1 \rfloor$ makes
  $H_1 \gg X$ and forces the $[2X]$ box average strictly below $(\delta/L')^{C L^2}$ for all
  $q_1, q_2 \ge 1$.
* `input_concat_iter`: repaired iterated uniform Diophantine concatenation lemma producing
  progression moduli $1 \le q_1, q_2 \le (L'/\delta)^{C L^2}$ with large $[2X] \times [H_1]^2
  \times [H_2]^2$ box average.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 2:
* `\label{lem:input-concat-2-iter}`:
  `input_concat_iter`, `input_concat_iter_erratum_counterexample`.

## Formalization Notes

In `sums-products-main.tex` (`arXiv:2511.09365v2`), Lemma `\label{lem:input-concat-2-iter}`
(line 376) writes $(L'/\delta)^{C L^2}$ instead of $(\delta/L')^{C L^2}$ in the upper-bound
conditions $T_i D_i \le (\delta/L')^{C L^2} X$ and $H_i \le (\delta/L')^{C L^2} T_i D_i$ (compare
Lemma `\label{lem:input-concat-2}` on line 365 and its invocation in Section 5, lines 660--662).
`input_concat_iter_erratum_counterexample` verifies that under the literal $(L'/\delta)^{C L^2}$
bounds, the conclusion fails for arbitrarily large $X$; `input_concat_iter` formalizes the
intended $(\delta/L')^{C L^2}$ formulation used in the proof and in Section 5.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Difference-Operator Symmetry, Positivity, and Averaging Helpers -/

private lemma diffOpScaled_comm (a h₁ h₁' b h₂ h₂' : ℤ) (ψ : ℤ → ℂ) (x : ℤ) :
    diffOpScaled a h₁ h₁' (diffOpScaled b h₂ h₂' ψ) x =
      diffOpScaled b h₂ h₂' (diffOpScaled a h₁ h₁' ψ) x := by
  simp only [diffOpScaled_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have e1 : x + a * h₁ + b * h₂ = x + b * h₂ + a * h₁ := by ring
  have e2 : x + a * h₁ + b * h₂' = x + b * h₂' + a * h₁ := by ring
  have e3 : x + a * h₁' + b * h₂ = x + b * h₂ + a * h₁' := by ring
  have e4 : x + a * h₁' + b * h₂' = x + b * h₂' + a * h₁' := by ring
  rw [e1, e2, e3, e4]; ring

private lemma unifAvg_diffOpScaled_eq_norm_sq (T : ℕ) (s : ℤ) (g : ℤ → ℂ) (x : ℤ) :
    unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun t ↦ diffOpScaled s t.1 t.2 g x) =
      ((‖unifAvg (intervalIcc T) (fun t ↦ g (x + s * t))‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
    Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv, diffOpScaled_apply]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]

private lemma unifAvg_re {α : Type*} (A : Finset α) (F : α → ℂ) :
    (unifAvg A F).re = (A.card : ℝ)⁻¹ * ∑ a ∈ A, (F a).re := by
  rw [unifAvg_def, Complex.mul_re]
  have hcast : ((A.card : ℂ)⁻¹) = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero, Complex.re_sum]

private lemma unifAvg_eq_one_of_forall {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {F : α → ℂ} (hF : ∀ a ∈ A, F a = 1) : unifAvg A F = 1 := by
  rw [unifAvg_def, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne')]

private lemma unifAvg_swap {α β : Type*} (A : Finset α) (B : Finset β) (F : α → β → ℂ) :
    unifAvg A (fun a ↦ unifAvg B (fun b ↦ F a b)) =
      unifAvg B (fun b ↦ unifAvg A (fun a ↦ F a b)) := by
  simp only [unifAvg_def, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unifAvg_S_diffOpScaled_re_nonneg (T : ℕ) (S : Finset ℤ) (g : ℤ → ℂ) (x : ℤ) :
    0 ≤ (unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun t ↦
      unifAvg S (fun s ↦ diffOpScaled s t.1 t.2 g x))).re := by
  rw [unifAvg_swap, unifAvg_re]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ ?_)
  rw [unifAvg_diffOpScaled_eq_norm_sq, Complex.ofReal_re]; exact sq_nonneg _

private lemma unifAvg_S_diffOpScaled_re_le_one (T : ℕ) (S : Finset ℤ) {g : ℤ → ℂ}
    (hg : IsOneBounded g) (x : ℤ) :
    (unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun t ↦
      unifAvg S (fun s ↦ diffOpScaled s t.1 t.2 g x))).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_unifAvg_le _ _ zero_le_one fun t _ ↦
    norm_unifAvg_le _ _ zero_le_one fun s _ ↦ hg.diffOpScaled s t.1 t.2 x)

private lemma unifAvg_diffOpScaled_eq_corr (N T : ℕ) (S : Finset ℤ) (f : ℤ → ℂ) :
    unifAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun t ↦
      unifAvg S (fun s ↦ diffOpScaled s t.1 t.2 f (n : ℤ)))) =
    unifAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
      unifAvg S (fun s ↦
        f ((n : ℤ) + (p.1 : ℤ) * s) * starRingEnd ℂ (f ((n : ℤ) + (p.2 : ℤ) * s))))) := by
  refine congrArg (unifAvg (intervalIcc N)) (funext fun n ↦
    congrArg (unifAvg (intervalIcc T ×ˢ intervalIcc T)) (funext fun p ↦
      congrArg (unifAvg S) (funext fun s ↦ ?_)))
  simp only [diffOpScaled_apply, mul_comm s (p.1 : ℤ), mul_comm s (p.2 : ℤ)]

private lemma unifAvg_five_to_prod {α β γ δ ε : Type*} (K : Finset α) (P₁ : Finset β)
    (P₂ : Finset γ) (S₁ : Finset δ) (S₂ : Finset ε) (F : α → β → γ → δ → ε → ℂ) :
    unifAvg K (fun n ↦ unifAvg P₁ (fun t₁ ↦ unifAvg P₂ (fun t₂ ↦
      unifAvg S₁ (fun s₁ ↦ unifAvg S₂ (fun s₂ ↦ F n t₁ t₂ s₁ s₂))))) =
    unifAvg (P₂ ×ˢ S₂) (fun b ↦ unifAvg K (fun n ↦ unifAvg P₁ (fun t₁ ↦
      unifAvg S₁ (fun s₁ ↦ F n t₁ b.1 s₁ b.2)))) := by
  rw [unifAvg_product P₂ S₂ (fun t₂ s₂ ↦ unifAvg K (fun n ↦
    unifAvg P₁ (fun t₁ ↦ unifAvg S₁ (fun s₁ ↦ F n t₁ t₂ s₁ s₂))))]
  simp_rw [unifAvg_swap S₂ K]; rw [unifAvg_swap P₂ K]; congr 1; ext n
  simp_rw [unifAvg_swap S₂ P₁]; rw [unifAvg_swap P₂ P₁]; congr 1; ext t₁
  congr 1; ext t₂; exact unifAvg_swap S₁ S₂ _

private lemma b2_u1NormSq_eq_p1_avg (N₂ q₁ H₁ T₂ : ℕ) (S₂ : Finset ℤ) (ψ : ℤ → ℂ) :
    let B₂ := (intervalIcc T₂ ×ˢ intervalIcc T₂) ×ˢ S₂
    let P₁ := intervalIcc H₁ ×ˢ intervalIcc H₁
    (B₂.card : ℝ)⁻¹ * ∑ b ∈ B₂, u1NormSq N₂ q₁ H₁ (diffOpScaled b.2 b.1.1 b.1.2 ψ) =
      (P₁.card : ℝ)⁻¹ * ∑ h₁ ∈ P₁,
        (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg S₂ (fun s₂ ↦
            diffOpScaled s₂ t₂.1 t₂.2 (diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ) (n : ℤ))))).re := by
  intro B₂ P₁
  have hlhs : ∀ b : (ℕ × ℕ) × ℤ, u1NormSq N₂ q₁ H₁ (diffOpScaled b.2 b.1.1 b.1.2 ψ) =
      (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P₁ (fun h₁ ↦
        diffOpScaled b.2 b.1.1 b.1.2 (diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ) (n : ℤ)))).re := fun b ↦ by
    have h1 := congrArg Complex.re (u1NormSq_eq_diffOp N₂ q₁ H₁ (diffOpScaled b.2 b.1.1 b.1.2 ψ))
    rw [Complex.ofReal_re] at h1; rw [h1]; congr 1; congr 1; ext n; congr 1; ext h₁
    exact diffOpScaled_comm _ _ _ _ _ _ _ _
  simp_rw [hlhs, ← unifAvg_re]; congr 1
  simp_rw [unifAvg_swap (intervalIcc N₂) P₁]; rw [unifAvg_swap B₂ P₁]
  congr 1; ext h₁; rw [unifAvg_swap B₂ (intervalIcc N₂)]; congr 1; ext n
  exact unifAvg_product (intervalIcc T₂ ×ˢ intervalIcc T₂) S₂
    (fun t₂ s₂ ↦ diffOpScaled s₂ t₂.1 t₂.2 (diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ) (n : ℤ))

private lemma p1_u1NormSq_eq_box_avg (N₂ q₁ q₂ H₁ H₂ : ℕ) (ψ : ℤ → ℂ) :
    let P₁ := intervalIcc H₁ ×ˢ intervalIcc H₁; let P₂ := intervalIcc H₂ ×ˢ intervalIcc H₂
    (P₁.card : ℝ)⁻¹ * ∑ h₁ ∈ P₁, u1NormSq N₂ q₂ H₂ (diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ) =
      (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P₁ (fun h₁ ↦ unifAvg P₂ (fun h₂ ↦
        diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re := by
  intro P₁ P₂
  have hlhs : ∀ h₁ : ℕ × ℕ, u1NormSq N₂ q₂ H₂ (diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ) =
      (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P₂ (fun h₂ ↦
        diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ)))).re := by
    intro h₁
    have h1 := congrArg Complex.re (u1NormSq_eq_diffOp N₂ q₂ H₂ (diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ))
    rw [Complex.ofReal_re] at h1; rw [h1]; congr 1; congr 1; ext n; congr 1; ext h₂
    exact diffOpScaled_comm _ _ _ _ _ _ _ _
  simp_rw [hlhs, ← unifAvg_re]; exact congrArg Complex.re (unifAvg_swap P₁ (intervalIcc N₂) _)

private lemma card_filter_ge_of_avg_ge {α : Type*} (A : Finset α) (hA : 0 < (A.card : ℝ))
    {v : α → ℝ} {c : ℝ} (hv1 : ∀ a ∈ A, v a ≤ 1) (hc0 : 0 ≤ c)
    (havg : 2 * c ≤ (A.card : ℝ)⁻¹ * ∑ a ∈ A, v a) :
    c * (A.card : ℝ) ≤ ((A.filter (fun a ↦ c ≤ v a)).card : ℝ) := by
  classical
  have hsum := (le_inv_mul_iff₀ hA).mp havg
  have hle : ∑ a ∈ A, v a ≤ ((A.filter (fun a ↦ c ≤ v a)).card : ℝ) + (A.card : ℝ) * c :=
    calc ∑ a ∈ A, v a
        ≤ ∑ a ∈ A, ((if c ≤ v a then (1 : ℝ) else 0) + c) := Finset.sum_le_sum fun a ha ↦ by
          split_ifs with hge <;> linarith [hv1 a ha]
      _ = ((A.filter (fun a ↦ c ≤ v a)).card : ℝ) + (A.card : ℝ) * c := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, mul_one]
  linarith

private lemma pigeonhole_u1NormSq_avg {α : Type*} {A A_good : Finset α}
    (hA : 0 < (A.card : ℝ)) (hsub : A_good ⊆ A) {N H : ℕ} {g : α → ℤ → ℂ}
    {c B u : ℝ} (hB1 : 1 ≤ B) (hu0 : 0 ≤ u) (hcard : c * (A.card : ℝ) ≤ (A_good.card : ℝ))
    (hex : ∀ a ∈ A_good, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ B ∧ u ≤ u1NormSq N q H (g a)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ B ∧
      (c / B) * u ≤ (A.card : ℝ)⁻¹ * ∑ a ∈ A, u1NormSq N q H (g a) := by
  classical
  let Q : ℕ := ⌊B⌋₊; have hQ_pos : 1 ≤ Q := Nat.floor_pos.mpr hB1
  have hQ_R : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hQ_le : (Q : ℝ) ≤ B := Nat.floor_le (by linarith)
  let ch : α → ℕ := fun a ↦ if ha : a ∈ A_good then Classical.choose (hex a ha) else 1
  have hmaps : ∀ a ∈ A_good, ch a ∈ intervalIcc Q := fun a ha ↦ by
    have hspec := Classical.choose_spec (hex a ha)
    have hch : ch a = Classical.choose (hex a ha) := by simp [ch, ha]
    rw [mem_intervalIcc, hch]; exact ⟨hspec.1, Nat.le_floor hspec.2.1⟩
  have hq_ex : ∃ q ∈ intervalIcc Q,
      (A_good.card : ℝ) / (Q : ℝ) ≤ ((A_good.filter (fun a ↦ ch a = q)).card : ℝ) := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty (intervalIcc_nonempty_iff.mpr hQ_pos) hall
    have hfib : (∑ q ∈ intervalIcc Q, ((A_good.filter (fun a ↦ ch a = q)).card : ℝ)) =
        (A_good.card : ℝ) := by exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_div_cancel₀ _ hQ_R.ne', hfib] at hlt
    linarith
  obtain ⟨q, hq_mem, hq_card⟩ := hq_ex
  have hq_le : (q : ℝ) ≤ B :=
    (show (q : ℝ) ≤ Q by exact_mod_cast (mem_intervalIcc.mp hq_mem).2).trans hQ_le
  refine ⟨q, (mem_intervalIcc.mp hq_mem).1, hq_le, ?_⟩
  let A_q := A_good.filter (fun a ↦ ch a = q)
  have hAq_sub : A_q ⊆ A := (Finset.filter_subset _ _).trans hsub
  have hAq_card : (c / B) * (A.card : ℝ) ≤ (A_q.card : ℝ) :=
    calc (c / B) * (A.card : ℝ) = (c * (A.card : ℝ)) / B := div_mul_eq_mul_div c B _
      _ ≤ (A_good.card : ℝ) / (Q : ℝ) := div_le_div₀ (by positivity) hcard hQ_R hQ_le
      _ ≤ (A_q.card : ℝ) := hq_card
  have hsum_ge : ((c / B) * u) * (A.card : ℝ) ≤ ∑ a ∈ A, u1NormSq N q H (g a) :=
    calc ((c / B) * u) * (A.card : ℝ) = ((c / B) * (A.card : ℝ)) * u := by ring
      _ ≤ (A_q.card : ℝ) * u := mul_le_mul_of_nonneg_right hAq_card hu0
      _ = ∑ _a ∈ A_q, u := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A_q, u1NormSq N q H (g a) := Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨haG, hch_eq⟩ := Finset.mem_filter.mp ha
          have hspec := (Classical.choose_spec (hex a haG)).2.2
          have hch : ch a = Classical.choose (hex a haG) := by simp [ch, haG]
          rwa [← hch, hch_eq] at hspec
      _ ≤ ∑ a ∈ A, u1NormSq N q H (g a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAq_sub fun _ _ _ ↦ u1NormSq_nonneg _ _ _ _
  exact (le_inv_mul_iff₀ hA).mpr (by linarith)

private lemma dyadicInterval_sub_intervalIcc_two {X : ℝ} (hX : 2 ≤ X) :
    dyadicInterval X ⊆ intervalIcc ⌊2 * X⌋₊ := fun n hn ↦ by
  obtain ⟨hlo, hhi⟩ := mem_dyadicInterval.mp hn
  have hn1 : 1 ≤ n := by by_contra! hlt; rw [Nat.lt_one_iff.mp hlt, Nat.cast_zero] at hlo; linarith
  exact mem_intervalIcc.mpr ⟨hn1, (Nat.le_floor_iff (by positivity)).mpr hhi.le⟩

private lemma quarter_floor_two_le_card_dyadicInterval {X : ℝ} (hX : 2 ≤ X) :
    (⌊2 * X⌋₊ : ℝ) / 4 ≤ ((dyadicInterval X).card : ℝ) := by
  rw [dyadicInterval_def, Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith))]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith), Nat.le_ceil (2 * X),
    Nat.floor_le (show 0 ≤ 2 * X by positivity)]

private lemma quarter_dyadic_le_intervalIcc_two {X : ℝ} (hX : 2 ≤ X) {Φ : ℕ → ℝ}
    (hΦ : ∀ n : ℕ, 0 ≤ Φ n) :
    (1 / 4 : ℝ) * (((dyadicInterval X).card : ℝ)⁻¹ * ∑ n ∈ dyadicInterval X, Φ n) ≤
      ((⌊2 * X⌋₊ : ℝ)⁻¹ * ∑ n ∈ intervalIcc ⌊2 * X⌋₊, Φ n) := by
  have hN₂ : (0 : ℝ) < ⌊2 * X⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  have hcard := quarter_floor_two_le_card_dyadicInterval hX
  have hdyad_pos : (0 : ℝ) < (dyadicInterval X).card := by linarith
  have hsum_nn : 0 ≤ ∑ n ∈ dyadicInterval X, Φ n := Finset.sum_nonneg fun n _ ↦ hΦ n
  rw [le_inv_mul_iff₀ hN₂]
  calc (⌊2 * X⌋₊ : ℝ) * ((1 / 4) * (((dyadicInterval X).card : ℝ)⁻¹ * ∑ n ∈ dyadicInterval X, Φ n))
      = (((⌊2 * X⌋₊ : ℝ) / 4) * ((dyadicInterval X).card : ℝ)⁻¹) * ∑ n ∈ dyadicInterval X, Φ n := by
        ring
    _ ≤ (((dyadicInterval X).card : ℝ) * ((dyadicInterval X).card : ℝ)⁻¹) *
          ∑ n ∈ dyadicInterval X, Φ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hsum_nn
    _ = ∑ n ∈ dyadicInterval X, Φ n := by rw [mul_inv_cancel₀ hdyad_pos.ne', one_mul]
    _ ≤ ∑ n ∈ intervalIcc ⌊2 * X⌋₊, Φ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (dyadicInterval_sub_intervalIcc_two hX)
          fun n _ _ ↦ hΦ n

private lemma le_floor_two_mul {X : ℝ} (hX : 2 ≤ X) : X ≤ (⌊2 * X⌋₊ : ℝ) := by
  linarith [Nat.lt_floor_add_one (2 * X)]

/-! ### 2. Source-Erratum Counterexample (`input_concat_iter_erratum_counterexample`) -/

private lemma isDiophantine_Ioc_one {M : ℕ} (hM : 1 ≤ M) :
    IsDiophantine 1 1 (M : ℝ) (Finset.Ioc (0 : ℤ) (M : ℤ)) := by
  rw [isDiophantine_iff]
  intro η hη0 hη_half θ havg
  refine ⟨1, le_rfl, ?_, ?_⟩
  · rw [Nat.cast_one, Real.rpow_one, one_div]; exact (one_le_inv₀ hη0).mpr (by linarith)
  · rw [Nat.cast_one, one_mul, Real.rpow_one]
    by_cases hd0 : Real.distInt θ = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ) (Ne.symm hd0)
      have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hcard : (Finset.Ioc (0 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Ioc]; omega
      have hcap : ‖unifAvg (Finset.Ioc (0 : ℤ) (M : ℤ))
          (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ)))‖ ≤ (Real.distInt θ)⁻¹ / (M : ℝ) := by
        rw [unifAvg_def, hcard, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
        refine div_le_div_of_nonneg_right ?_ hM0.le
        have hcomm : (∑ s ∈ Finset.Ioc (0 : ℤ) (M : ℤ), CircleMethod.stdExp (θ * (s : ℝ))) =
            ∑ s ∈ Finset.Ioc (0 : ℤ) (M : ℤ), CircleMethod.stdExp ((s : ℝ) * θ) :=
          Finset.sum_congr rfl fun s _ ↦ congrArg CircleMethod.stdExp (mul_comm _ _)
        rw [hcomm]
        exact (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega) θ).trans
          (Real.expSumCap_le_inv_distInt hd_pos)
      have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hM0).mp (havg.trans hcap)) hd_pos.le
      rw [inv_mul_cancel₀ hd_pos.ne'] at hmul
      rw [le_div_iff₀ hM0, le_div_iff₀ hη0]; linarith

private lemma card_progression_in_dyadic_le {X_nat q H : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ((intervalIcc H).filter (fun h : ℕ ↦
      (X_nat : ℤ) ≤ a + (q : ℤ) * h ∧ a + (q : ℤ) * h < 2 * (X_nat : ℤ))).card ≤ X_nat := by
  let A := (intervalIcc H).filter (fun h : ℕ ↦
    (X_nat : ℤ) ≤ a + (q : ℤ) * h ∧ a + (q : ℤ) * h < 2 * (X_nat : ℤ))
  change A.card ≤ X_nat
  by_cases hAne : A.Nonempty
  · let hmin := A.min' hAne; let hmax := A.max' hAne
    have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
    have hmax_mem := (Finset.mem_filter.mp (Finset.max'_mem A hAne)).2
    have hle_mm : hmin ≤ hmax := Finset.min'_le A hmax (Finset.max'_mem A hAne)
    have hsub : A ⊆ Finset.Icc hmin hmax := fun h hh ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le A h hh, Finset.le_max' A h hh⟩
    have hdiffZ : (q : ℤ) * ((hmax : ℤ) - hmin) < (X_nat : ℤ) := by linarith
    have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
    have hnn : 0 ≤ (hmax : ℤ) - hmin := by omega
    have h1 : (hmax : ℤ) - hmin ≤ (q : ℤ) * ((hmax : ℤ) - hmin) := by nlinarith
    calc A.card ≤ (Finset.Icc hmin hmax).card := Finset.card_le_card hsub
      _ = hmax + 1 - hmin := Nat.card_Icc hmin hmax
      _ ≤ X_nat := by omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; simp [hAne]

/-- Counterexample to the literal $(L'/\delta)^{C L^2}$ upper-bound formulation of
Lemma `\label{lem:input-concat-2-iter}`: for every $\delta_0 > 0$, $C \ge 1$, and arbitrarily
large threshold $X_0$, there exist valid parameters with $X \ge X_0$, $(1, 1, D_i)$-diophantine
sets $S_i \subseteq [-4D_i, 4D_i]$, and a $1$-bounded indicator $\psi$ satisfying all printed
hypotheses (including $T_i D_i \le (L'/\delta)^{C L^2} X$ and
$H_i \le (L'/\delta)^{C L^2} T_i D_i$), while the $[2X]$ box average is strictly smaller than
$(\delta/L')^{C L^2}$ for all $q_1, q_2 \ge 1$. -/
theorem input_concat_iter_erratum_counterexample (δ₀ C X₀ : ℝ) (hδ₀ : 0 < δ₀) (hC : 1 ≤ C) :
    ∃ (δ L L' D₁ D₂ X : ℝ) (T₁ T₂ H₁ H₂ : ℕ) (S₁ S₂ : Finset ℤ) (ψ : ℤ → ℂ),
      0 < δ ∧ δ ≤ δ₀ ∧ δ < 1 / 2 ∧
      1 ≤ L ∧ 1 ≤ L' ∧ 1 ≤ D₁ ∧ 1 ≤ D₂ ∧ X₀ ≤ X ∧ 2 ≤ X ∧
      1 ≤ T₁ ∧ 1 ≤ T₂ ∧ 1 ≤ H₁ ∧ 1 ≤ H₂ ∧
      IsDiophantine L L' D₁ S₁ ∧ IsDiophantine L L' D₂ S₂ ∧
      (∀ s ∈ S₁, |(s : ℝ)| ≤ 4 * D₁) ∧ (∀ s ∈ S₂, |(s : ℝ)| ≤ 4 * D₂) ∧
      (L' / δ) ^ (C * L ^ 2) ≤ D₁ ∧ (L' / δ) ^ (C * L ^ 2) ≤ D₂ ∧
      (L' / δ) ^ (C * L ^ 2) ≤ (T₁ : ℝ) ∧ (L' / δ) ^ (C * L ^ 2) ≤ (T₂ : ℝ) ∧
      (T₁ : ℝ) * D₁ ≤ (L' / δ) ^ (C * L ^ 2) * X ∧
      (T₂ : ℝ) * D₂ ≤ (L' / δ) ^ (C * L ^ 2) * X ∧
      (H₁ : ℝ) ≤ (L' / δ) ^ (C * L ^ 2) * ((T₁ : ℝ) * D₁) ∧
      (H₂ : ℝ) ≤ (L' / δ) ^ (C * L ^ 2) * ((T₂ : ℝ) * D₂) ∧
      IsOneBounded ψ ∧
      δ ≤ (unifAvg (dyadicInterval X) (fun n ↦
        unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
          unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
            unifAvg S₁ (fun s₁ ↦
              unifAvg S₂ (fun s₂ ↦
                diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))))))).re ∧
      ∀ q₁ q₂ : ℕ, 1 ≤ q₁ → 1 ≤ q₂ →
        (unifAvg (intervalIcc ⌊2 * X⌋₊) (fun n ↦
          unifAvg (intervalIcc H₁ ×ˢ intervalIcc H₁) (fun h₁ ↦
            unifAvg (intervalIcc H₂ ×ˢ intervalIcc H₂) (fun h₂ ↦
              diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
                (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re <
          (δ / L') ^ (C * L ^ 2) := by
  let δ : ℝ := min δ₀ (1 / 512)
  have hδ0 : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le_512 : δ ≤ 1 / 512 := min_le_right _ _
  have hinv_ge : (512 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  let R : ℝ := (1 / δ) ^ (C * (1 : ℝ) ^ 2)
  have hR_ge : 512 ≤ R :=
    (by rw [Real.rpow_one]; exact hinv_ge : (512 : ℝ) ≤ (1 / δ) ^ (1 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
  have hR_pos : 0 < R := by positivity
  let M : ℕ := max ⌈R⌉₊ (⌈max X₀ 1⌉₊ + 10)
  have hM_ge10 : 10 ≤ M := le_trans (by omega) (le_max_right _ _)
  have hM1 : 1 ≤ M := by omega
  have hM_ge_R : R ≤ (M : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_left _ _)
  have hM_ge_X₀ : X₀ ≤ (M : ℝ) := ((le_max_left X₀ 1).trans (Nat.le_ceil _)).trans
    (by exact_mod_cast (Nat.le_add_right _ 10).trans (le_max_right _ _))
  let X_nat : ℕ := 8 * M ^ 2; let X : ℝ := (X_nat : ℝ)
  have hX_eq : X = 8 * (M : ℝ) ^ 2 := by simp [X, X_nat]
  have hM_sq : (100 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hMR : (10 : ℝ) ≤ M := by exact_mod_cast hM_ge10
    nlinarith
  have hX_ge_X₀ : X₀ ≤ X := hM_ge_X₀.trans (by nlinarith [hX_eq, hM_sq])
  have hX2 : 2 ≤ X := by nlinarith [hX_eq, hM_sq]
  let H₁ : ℕ := ⌊R * ((M : ℝ) * (M : ℝ))⌋₊
  have hRM2_ge : 51200 ≤ R * ((M : ℝ) * (M : ℝ)) := by nlinarith
  have hH₁_pos : 1 ≤ H₁ := Nat.floor_pos.mpr (by linarith)
  have hH₁_le : (H₁ : ℝ) ≤ R * ((M : ℝ) * (M : ℝ)) := Nat.floor_le (by positivity)
  have hH₁_gt : (R / 16) * X ≤ (H₁ : ℝ) := by
    nlinarith [Nat.lt_floor_add_one (R * ((M : ℝ) * (M : ℝ))), hX_eq, hRM2_ge]
  let S : Finset ℤ := Finset.Ioc 0 (M : ℤ)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hPM_ne : (intervalIcc M ×ˢ intervalIcc M).Nonempty :=
    (intervalIcc_nonempty_iff.mpr hM1).product (intervalIcc_nonempty_iff.mpr hM1)
  have hS_diam : ∀ s ∈ S, |(s : ℝ)| ≤ 4 * (M : ℝ) := fun s hs ↦ by
    obtain ⟨hs0, hsM⟩ := Finset.mem_Ioc.mp hs
    have hs0R : (0 : ℝ) < s := by exact_mod_cast hs0
    have hsMR : (s : ℝ) ≤ M := by exact_mod_cast hsM
    rw [abs_of_pos hs0R]; linarith
  let ψ : ℤ → ℂ := fun z ↦ if (X_nat : ℤ) ≤ z ∧ z < 2 * (X_nat : ℤ) then 1 else 0
  have hψ_bd : IsOneBounded ψ := fun z ↦ by dsimp [ψ]; split_ifs <;> simp
  refine ⟨δ, 1, 1, (M : ℝ), (M : ℝ), X, M, M, H₁, 1, S, S, ψ,
    hδ0, min_le_left _ _, lt_of_le_of_lt hδ_le_512 (by norm_num),
    le_rfl, le_rfl, by exact_mod_cast hM1, by exact_mod_cast hM1, hX_ge_X₀, hX2,
    hM1, hM1, hH₁_pos, le_rfl, isDiophantine_Ioc_one hM1, isDiophantine_Ioc_one hM1,
    hS_diam, hS_diam, hM_ge_R, hM_ge_R, hM_ge_R, hM_ge_R,
    by dsimp [R] at hR_ge ⊢; nlinarith [hX_eq], by dsimp [R] at hR_ge ⊢; nlinarith [hX_eq],
    hH₁_le, by dsimp [R] at hR_ge ⊢; nlinarith [hM_sq], hψ_bd, ?_, ?_⟩
  · have hdyad : dyadicInterval X = Finset.Ico X_nat (2 * X_nat) := by
      rw [dyadicInterval_def, Nat.ceil_natCast,
        show (2 : ℝ) * X = ((2 * X_nat : ℕ) : ℝ) by simp [X], Nat.ceil_natCast]
    have hcard_dyad : (dyadicInterval X).card = 8 * M ^ 2 := by
      rw [hdyad, Nat.card_Ico]; dsimp [X_nat]; omega
    let K_good : Finset ℕ := Finset.Ico X_nat (X_nat + 6 * M ^ 2)
    have hK_sub : K_good ⊆ dyadicInterval X := by
      rw [hdyad]; exact Finset.Ico_subset_Ico le_rfl (by dsimp [X_nat]; omega)
    have hK_card : K_good.card = 6 * M ^ 2 := by dsimp [K_good]; rw [Nat.card_Ico]; omega
    have hterm_nn : ∀ n : ℕ, 0 ≤ (unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₁ ↦
        unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₂ ↦
          unifAvg S (fun s₁ ↦ unifAvg S (fun s₂ ↦
            diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ)))))).re := fun n ↦ by
      iterate 4 (rw [unifAvg_re]; refine mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ ?_))
      simp only [diffOpScaled_apply]; dsimp [ψ]; split_ifs <;> simp
    have hterm_one : ∀ n ∈ K_good, (unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₁ ↦
        unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₂ ↦
          unifAvg S (fun s₁ ↦ unifAvg S (fun s₂ ↦
            diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ)))))).re = 1 := by
      intro n hn; obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hψ1 : ∀ t₁ ∈ intervalIcc M, ∀ t₂ ∈ intervalIcc M, ∀ s₁ ∈ S, ∀ s₂ ∈ S,
          ψ ((n : ℤ) + s₁ * t₁ + s₂ * t₂) = 1 := by
        intro t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂
        have ht₁' := mem_intervalIcc.mp ht₁; have ht₂' := mem_intervalIcc.mp ht₂
        have hs₁' := Finset.mem_Ioc.mp hs₁; have hs₂' := Finset.mem_Ioc.mp hs₂
        have hp1 : 0 ≤ s₁ * (t₁ : ℤ) := mul_nonneg hs₁'.1.le (by omega)
        have hp2 : 0 ≤ s₂ * (t₂ : ℤ) := mul_nonneg hs₂'.1.le (by omega)
        have hu1 : s₁ * (t₁ : ℤ) ≤ (M : ℤ) * M := mul_le_mul hs₁'.2 (by omega) (by omega) (by omega)
        have hu2 : s₂ * (t₂ : ℤ) ≤ (M : ℤ) * M := mul_le_mul hs₂'.2 (by omega) (by omega) (by omega)
        have hloZ : (X_nat : ℤ) ≤ (n : ℤ) + s₁ * t₁ + s₂ * t₂ := by omega
        have hX_Z : (X_nat : ℤ) = 8 * (M : ℤ) ^ 2 := by simp [X_nat]
        have hn_Z : (n : ℤ) < (X_nat : ℤ) + 6 * (M : ℤ) ^ 2 := by exact_mod_cast hn_hi
        have hhiZ : (n : ℤ) + s₁ * t₁ + s₂ * t₂ < 2 * (X_nat : ℤ) := by nlinarith
        dsimp [ψ]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hloZ, hhiZ⟩).elim
      have hval : unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₁ ↦
          unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₂ ↦
            unifAvg S (fun s₁ ↦ unifAvg S (fun s₂ ↦
              diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))))) = 1 :=
        unifAvg_eq_one_of_forall hPM_ne fun t₁ ht₁ ↦ unifAvg_eq_one_of_forall hPM_ne fun t₂ ht₂ ↦
          unifAvg_eq_one_of_forall hS_ne fun s₁ hs₁ ↦ unifAvg_eq_one_of_forall hS_ne fun s₂ hs₂ ↦ by
            rcases Finset.mem_product.mp ht₁ with ⟨ht₁1, ht₁2⟩
            rcases Finset.mem_product.mp ht₂ with ⟨ht₂1, ht₂2⟩
            simp only [diffOpScaled_apply, hψ1 t₁.1 ht₁1 t₂.1 ht₂1 s₁ hs₁ s₂ hs₂,
              hψ1 t₁.1 ht₁1 t₂.2 ht₂2 s₁ hs₁ s₂ hs₂, hψ1 t₁.2 ht₁2 t₂.1 ht₂1 s₁ hs₁ s₂ hs₂,
              hψ1 t₁.2 ht₁2 t₂.2 ht₂2 s₁ hs₁ s₂ hs₂, map_one, mul_one]
      rw [hval, Complex.one_re]
    rw [unifAvg_re, hcard_dyad]
    have hsum_ge : 6 * (M : ℝ) ^ 2 ≤ ∑ n ∈ dyadicInterval X,
        (unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₁ ↦
          unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun t₂ ↦
            unifAvg S (fun s₁ ↦ unifAvg S (fun s₂ ↦
              diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ)))))).re :=
      calc 6 * (M : ℝ) ^ 2 = ∑ _n ∈ K_good, (1 : ℝ) := by
            rw [Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]; simp
        _ = ∑ n ∈ K_good, _ := Finset.sum_congr rfl fun n hn ↦ (hterm_one n hn).symm
        _ ≤ ∑ n ∈ dyadicInterval X, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun n _ _ ↦ hterm_nn n
    have h34 : (3 / 4 : ℝ) ≤ (((8 * M ^ 2 : ℕ) : ℝ)⁻¹) * (6 * (M : ℝ) ^ 2) := by
      push_cast; field_simp [(show (M : ℝ) ≠ 0 by positivity)]; norm_num
    exact (hδ_le_512.trans (by norm_num : (1 / 512 : ℝ) ≤ 3 / 4)).trans
      (h34.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity)))
  · intro q₁ q₂ hq₁ _hq₂
    have hN2 : ⌊2 * X⌋₊ = 2 * X_nat := by
      rw [show (2 : ℝ) * X = ((2 * X_nat : ℕ) : ℝ) by simp [X]]; exact Nat.floor_natCast _
    have hpt_bd : ∀ n ∈ intervalIcc ⌊2 * X⌋₊, ∀ h₂ ∈ intervalIcc 1 ×ˢ intervalIcc 1,
        (unifAvg (intervalIcc H₁ ×ˢ intervalIcc H₁) (fun h₁ ↦
          diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
            (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))).re ≤ (X / (H₁ : ℝ)) ^ 2 := by
      intro n _ h₂ _
      let g := diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ
      change (unifAvg (intervalIcc H₁ ×ˢ intervalIcc H₁)
        (fun h₁ ↦ diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 g (n : ℤ))).re ≤ (X / (H₁ : ℝ)) ^ 2
      rw [unifAvg_diffOpScaled_eq_norm_sq, Complex.ofReal_re]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      let A := (intervalIcc H₁).filter (fun h : ℕ ↦
        (X_nat : ℤ) ≤ ((n : ℤ) + (q₂ : ℤ) * h₂.1) + (q₁ : ℤ) * h ∧
          ((n : ℤ) + (q₂ : ℤ) * h₂.1) + (q₁ : ℤ) * h < 2 * (X_nat : ℤ))
      have hvanish : ∀ h ∈ intervalIcc H₁, h ∉ A → g ((n : ℤ) + (q₁ : ℤ) * h) = 0 := by
        intro h hh hnotA
        have hψ0 : ψ ((n : ℤ) + (q₁ : ℤ) * h + (q₂ : ℤ) * h₂.1) = 0 := by
          dsimp [ψ]; refine ite_eq_right_iff.mpr fun hmem ↦
            (hnotA (Finset.mem_filter.mpr ⟨hh, by linarith [hmem.1], by linarith [hmem.2]⟩)).elim
        change diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ ((n : ℤ) + (q₁ : ℤ) * h) = 0
        rw [diffOpScaled_apply, hψ0, zero_mul]
      rw [unifAvg_def, card_intervalIcc, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg H₁)
      rw [← Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot ↦ hvanish h hh hnot]
      have hg1 : IsOneBounded g := hψ_bd.diffOpScaled _ _ _
      calc ‖∑ h ∈ A, g ((n : ℤ) + (q₁ : ℤ) * h)‖
          ≤ ∑ h ∈ A, ‖g ((n : ℤ) + (q₁ : ℤ) * h)‖ := norm_sum_le _ _
        _ ≤ ∑ _h ∈ A, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ hg1 _
        _ = (A.card : ℝ) := by simp
        _ ≤ X := Nat.cast_le.mpr (card_progression_in_dyadic_le hq₁ ((n : ℤ) + (q₂ : ℤ) * h₂.1))
    have hbox_le : (unifAvg (intervalIcc ⌊2 * X⌋₊) (fun n ↦
        unifAvg (intervalIcc H₁ ×ˢ intervalIcc H₁) (fun h₁ ↦
          unifAvg (intervalIcc 1 ×ˢ intervalIcc 1) (fun h₂ ↦
            diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
              (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re ≤ (X / (H₁ : ℝ)) ^ 2 := by
      rw [unifAvg_re]
      have hN2_pos : (0 : ℝ) < (intervalIcc ⌊2 * X⌋₊).card := by
        rw [card_intervalIcc, hN2]; dsimp [X_nat]; positivity
      have hinner : ∀ n ∈ intervalIcc ⌊2 * X⌋₊,
          (unifAvg (intervalIcc H₁ ×ˢ intervalIcc H₁) (fun h₁ ↦
            unifAvg (intervalIcc 1 ×ˢ intervalIcc 1) (fun h₂ ↦
              diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
                (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ)))).re ≤ (X / (H₁ : ℝ)) ^ 2 := by
        intro n hn; rw [unifAvg_swap, unifAvg_re, Finset.card_product, card_intervalIcc]
        have hsum4 := Finset.sum_le_sum (fun h₂ hh₂ ↦ hpt_bd n hn h₂ hh₂)
        rw [Finset.sum_const, Finset.card_product, card_intervalIcc, nsmul_eq_mul] at hsum4
        norm_num at hsum4 ⊢; exact hsum4
      calc ((intervalIcc ⌊2 * X⌋₊).card : ℝ)⁻¹ * ∑ n ∈ intervalIcc ⌊2 * X⌋₊, _
          ≤ ((intervalIcc ⌊2 * X⌋₊).card : ℝ)⁻¹ *
              ∑ _n ∈ intervalIcc ⌊2 * X⌋₊, (X / (H₁ : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
        _ = (X / (H₁ : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN2_pos.ne', one_mul]
    have hratio : X / (H₁ : ℝ) ≤ 16 / R := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hH₁_pos) hR_pos]; nlinarith
    have hinvR : (δ / 1) ^ (C * (1 : ℝ) ^ 2) = R⁻¹ := by
      dsimp [R]; rw [div_one, one_div, Real.inv_rpow hδ0.le, inv_inv]
    rw [hinvR]; refine hbox_le.trans_lt ?_
    calc (X / (H₁ : ℝ)) ^ 2 ≤ (16 / R) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
      _ = (256 / R) * R⁻¹ := by field_simp [hR_pos.ne']; ring
      _ ≤ (1 / 2) * R⁻¹ := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hR_pos).mpr (by linarith)) (by positivity)
      _ < R⁻¹ := by linarith [inv_pos.mpr hR_pos]

/-! ### 3. Repaired Iterated Diophantine Concatenation (`input_concat_iter`) -/

private lemma div_rpow_eq_inv_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : ℝ) :
    (a / b) ^ e = ((b / a) ^ e)⁻¹ := by rw [← inv_div b a, Real.inv_rpow (by positivity)]

private lemma ratio_mono_exp {δ L' a b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL' : 1 ≤ L')
    (hab : a ≤ b) : (L' / δ) ^ a ≤ (L' / δ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le ((one_le_div hδ0).mpr (hδ1.trans hL')) hab

private lemma inv_ratio_anti_exp {δ L' a b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL' : 1 ≤ L')
    (hab : a ≤ b) : (δ / L') ^ b ≤ (δ / L') ^ a :=
  Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one (by positivity)).mpr
    (hδ1.trans hL')) hab

private lemma rpow_le_of_div_le {a b x k e : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (he : 0 ≤ e) (hle : b / a ≤ x ^ k) : (b / a) ^ e ≤ x ^ (k * e) :=
  (Real.rpow_le_rpow (div_nonneg hb.le ha.le) hle he).trans_eq (Real.rpow_mul hx.le k e).symm

private lemma rpow_inv_le_div_rpow {a b δ L' k e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ0 : 0 < δ) (hL'0 : 0 < L') (he : 0 ≤ e) (hle : b / a ≤ (L' / δ) ^ k) :
    (δ / L') ^ (k * e) ≤ (a / b) ^ e := by
  rw [div_rpow_eq_inv_rpow hδ0 hL'0, div_rpow_eq_inv_rpow ha hb]
  exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hb ha) e)
    (rpow_le_of_div_le ha hb (div_pos hL'0 hδ0) he hle)

private lemma rpow_div_rpow_mul {δ L' a b c : ℝ} (hδ0 : 0 < δ) (hL'0 : 0 < L') :
    ((δ / L') ^ a / (L' / δ) ^ b) * (δ / L') ^ c = (δ / L') ^ (a + b + c) := by
  rw [div_eq_mul_inv ((δ / L') ^ a), ← div_rpow_eq_inv_rpow hδ0 hL'0,
    ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]

private lemma eight_div_ratio_le_sq {δ L' : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (hL' : 1 ≤ L') : L' / (δ / 8) ≤ (L' / δ) ^ (2 : ℝ) := by
  have h8 : (8 : ℝ) ≤ L' / δ :=
    ((le_div_iff₀ hδ0).mpr (by linarith only [hδ])).trans (div_le_div_of_nonneg_right hL' hδ0.le)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
    show L' / (δ / 8) = 8 * (L' / δ) by ring]
  exact mul_le_mul_of_nonneg_right h8 (by positivity)

private lemma two_mul_rpow_succ_le {δ L L' a : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (hL : 1 ≤ L) (hL' : 1 ≤ L') : 2 * (δ / L') ^ ((a + 1) * L) ≤ (δ / L') ^ (a * L) := by
  have h1 : (δ / L') ^ L ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (L' / δ) ^ L :=
      (by rw [Real.rpow_one]
          exact ((le_div_iff₀ hδ0).mpr (by linarith only [hδ])).trans
            (div_le_div_of_nonneg_right hL' hδ0.le) : (2 : ℝ) ≤ (L' / δ) ^ (1 : ℝ)).trans
        (ratio_mono_exp hδ0 (by linarith only [hδ]) hL' hL)
    rw [div_rpow_eq_inv_rpow hδ0 (by linarith only [hL']), one_div]
    exact inv_anti₀ (by norm_num) h2
  rw [show (a + 1) * L = L + a * L by ring, Real.rpow_add (by positivity), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)).trans_eq (one_mul _)

private lemma second_ratio_le {δ L L' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : 1 ≤ L) (hL' : 1 ≤ L') : L' / ((δ / L') ^ (119 * L)) ≤ (L' / δ) ^ (120 * L) := by
  have hL'_le : L' ≤ (L' / δ) ^ L :=
    (by rw [Real.rpow_one, le_div_iff₀ hδ0]
        nlinarith only [hδ0, hδ1, hL'] : L' ≤ (L' / δ) ^ (1 : ℝ)).trans
      (ratio_mono_exp hδ0 hδ1 hL' hL)
  rw [div_rpow_eq_inv_rpow hδ0 (by linarith only [hL']), div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_right hL'_le (by positivity)).trans_eq
    (by rw [← Real.rpow_add (by positivity)]; congr 1; ring)

private lemma exists_concat_family_step :
    ∃ δ_u > 0, δ_u < 1 / 2 ∧
      ∀ {α : Type} {A : Finset α} {f : α → ℤ → ℂ} {η L L' D : ℝ} {N T H : ℕ} {S : Finset ℤ},
        0 < (A.card : ℝ) → (∀ a ∈ A, IsOneBounded (f a)) →
        0 < η → η ≤ δ_u → 1 ≤ L → 1 ≤ L' → 1 ≤ D → 1 ≤ N → 1 ≤ T → 1 ≤ H →
        IsDiophantine L L' D S → (∀ s ∈ S, |(s : ℝ)| ≤ 4 * D) →
        (L' / η) ^ (8 * L) ≤ D → (L' / η) ^ (8 * L) ≤ (T : ℝ) →
        (T : ℝ) * D ≤ (η / L') ^ (50 * L) * (N : ℝ) →
        (H : ℝ) ≤ (η / L') ^ (50 * L) * ((T : ℝ) * D) →
        2 * η ≤ (A.card : ℝ)⁻¹ * ∑ a ∈ A,
          (unifAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun t ↦
            unifAvg S (fun s ↦ diffOpScaled s t.1 t.2 (f a) (n : ℤ))))).re →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / η) ^ (8 * L) ∧
          (η / L') ^ (59 * L) ≤ (A.card : ℝ)⁻¹ * ∑ a ∈ A, u1NormSq N q H (f a) := by
  classical
  obtain ⟨δ_u, hδ_u0, hδ_u_half, hconcat_u⟩ := input_concat_unif
  refine ⟨δ_u, hδ_u0, hδ_u_half, fun {α A f η L L' D N T H S} hA hf hη0 hη_u hL hL' hD hN hT hH
    hS_dioph hS_diam hD_ge hT_ge hTD_le hH_le havg ↦ ?_⟩
  have hη1 : η ≤ 1 := by linarith only [hη_u, hδ_u_half]
  have hL'0 : 0 < L' := by linarith only [hL']
  have hN_R : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbase1 : 1 ≤ L' / η := (one_le_div hη0).mpr (hη1.trans hL')
  let w : α → ℝ := fun a ↦ (unifAvg (intervalIcc N) (fun n ↦
    unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun t ↦
      unifAvg S (fun s ↦ diffOpScaled s t.1 t.2 (f a) (n : ℤ))))).re
  have hw1 : ∀ a ∈ A, w a ≤ 1 := fun a ha ↦ by
    dsimp only [w]; rw [unifAvg_re, card_intervalIcc]
    calc (N : ℝ)⁻¹ * ∑ n ∈ intervalIcc N, _
        ≤ (N : ℝ)⁻¹ * ∑ _n ∈ intervalIcc N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
            unifAvg_S_diffOpScaled_re_le_one T S (hf a ha) _) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN_R.ne']
  let A_good := A.filter (fun a ↦ η ≤ w a)
  have hAg_card : η * (A.card : ℝ) ≤ (A_good.card : ℝ) :=
    card_filter_ge_of_avg_ge A hA hw1 hη0.le havg
  have hex : ∀ a ∈ A_good, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / η) ^ (8 * L) ∧
      (η / L') ^ (50 * L) ≤ u1NormSq N q H (f a) := fun a ha ↦ by
    obtain ⟨haA, hwa⟩ := Finset.mem_filter.mp ha
    have hcorr : η ≤ (unifAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
          unifAvg S (fun s ↦ (f a) ((n : ℤ) + (p.1 : ℤ) * s) *
            starRingEnd ℂ ((f a) ((n : ℤ) + (p.2 : ℤ) * s)))))).re := by
      dsimp only [w] at hwa; rwa [← unifAvg_diffOpScaled_eq_corr N T S (f a)]
    obtain ⟨q, hq1, hq_le, hu1⟩ := hconcat_u hη0 hη_u hL hL' hD hN hT hH
      hS_dioph hS_diam hD_ge hT_ge hTD_le hH_le (hf a haA) hcorr
    have hsq : ((η / L') ^ (25 * L)) ^ 2 = (η / L') ^ (50 * L) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    exact ⟨q, hq1, hq_le, hsq.symm.trans_le ((pow_le_pow_left₀ (by positivity) hu1 2).trans_eq
      (u1Norm_sq N q H (f a)))⟩
  obtain ⟨q, hq1, hq_le, hraw⟩ := pigeonhole_u1NormSq_avg hA (Finset.filter_subset _ _)
    (Real.one_le_rpow hbase1 (by positivity)) (by positivity) hAg_card hex
  refine ⟨q, hq1, hq_le, (?_ : (η / L') ^ (59 * L) ≤ _).trans hraw⟩
  calc (η / L') ^ (59 * L)
      ≤ (η / L') ^ (1 + 8 * L + 50 * L) := inv_ratio_anti_exp hη0 hη1 hL' (by linarith only [hL])
    _ = (((η / L') ^ (1 : ℝ) / (L' / η) ^ (8 * L)) * (η / L') ^ (50 * L)) :=
        (rpow_div_rpow_mul hη0 hL'0).symm
    _ ≤ ((η / (L' / η) ^ (8 * L)) * (η / L') ^ (50 * L)) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (div_le_self hη0.le hL') (by positivity)) (by positivity)

/-- Iterated uniform Diophantine concatenation lemma: if a $1$-bounded function $\psi$ has large
two-fold difference-operator average over $(L, L', D_1)$- and $(L, L', D_2)$-diophantine sets
$S_1, S_2$ on $[X, 2X)$, then there exist progression moduli $1 \le q_1, q_2 \le
(L'/\delta)^{C L^2}$ with large $[2X] \times [H_1]^2 \times [H_2]^2$ box average. -/
theorem input_concat_iter :
    ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∃ C ≥ (1 : ℝ),
      ∀ {δ L L' D₁ D₂ X : ℝ} {T₁ T₂ H₁ H₂ : ℕ} {S₁ S₂ : Finset ℤ} {ψ : ℤ → ℂ},
        0 < δ → δ ≤ δ₀ → 1 ≤ L → 1 ≤ L' → 1 ≤ D₁ → 1 ≤ D₂ → 2 ≤ X →
        1 ≤ T₁ → 1 ≤ T₂ → 1 ≤ H₁ → 1 ≤ H₂ →
        IsDiophantine L L' D₁ S₁ → IsDiophantine L L' D₂ S₂ →
        (∀ s ∈ S₁, |(s : ℝ)| ≤ 4 * D₁) → (∀ s ∈ S₂, |(s : ℝ)| ≤ 4 * D₂) →
        (L' / δ) ^ (C * L ^ 2) ≤ D₁ → (L' / δ) ^ (C * L ^ 2) ≤ D₂ →
        (L' / δ) ^ (C * L ^ 2) ≤ (T₁ : ℝ) → (L' / δ) ^ (C * L ^ 2) ≤ (T₂ : ℝ) →
        (T₁ : ℝ) * D₁ ≤ (δ / L') ^ (C * L ^ 2) * X →
        (T₂ : ℝ) * D₂ ≤ (δ / L') ^ (C * L ^ 2) * X →
        (H₁ : ℝ) ≤ (δ / L') ^ (C * L ^ 2) * ((T₁ : ℝ) * D₁) →
        (H₂ : ℝ) ≤ (δ / L') ^ (C * L ^ 2) * ((T₂ : ℝ) * D₂) →
        IsOneBounded ψ →
        δ ≤ (unifAvg (dyadicInterval X) (fun n ↦
          unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
            unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
              unifAvg S₁ (fun s₁ ↦
                unifAvg S₂ (fun s₂ ↦
                  diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))))))).re →
        ∃ q₁ q₂ : ℕ, 1 ≤ q₁ ∧ 1 ≤ q₂ ∧
          (q₁ : ℝ) ≤ (L' / δ) ^ (C * L ^ 2) ∧ (q₂ : ℝ) ≤ (L' / δ) ^ (C * L ^ 2) ∧
          (δ / L') ^ (C * L ^ 2) ≤
            (unifAvg (intervalIcc ⌊2 * X⌋₊) (fun n ↦
              unifAvg (intervalIcc H₁ ×ˢ intervalIcc H₁) (fun h₁ ↦
                unifAvg (intervalIcc H₂ ×ˢ intervalIcc H₂) (fun h₂ ↦
                  diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
                    (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re := by
  obtain ⟨δ_u, hδ_u0, hδ_u_half, hfamily⟩ := exists_concat_family_step
  let δ₀ : ℝ := min δ_u (1 / 16); let C : ℝ := 7100
  refine ⟨δ₀, lt_min hδ_u0 (by norm_num), lt_of_le_of_lt (min_le_left _ _) hδ_u_half,
    C, by norm_num [C], ?_⟩
  intro δ L L' D₁ D₂ X T₁ T₂ H₁ H₂ S₁ S₂ ψ hδ0 hδ hL hL' hD₁ hD₂ hX2
    hT₁ hT₂ hH₁ hH₂ hS₁_dioph hS₂_dioph hS₁_diam hS₂_diam
    hD₁_ge hD₂_ge hT₁_ge hT₂_ge hTD₁_le hTD₂_le hH₁_le hH₂_le hψ havg
  have hδ_u : δ ≤ δ_u := hδ.trans (min_le_left _ _)
  have hδ16 : δ ≤ 1 / 16 := hδ.trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by linarith only [hδ16]
  have hL'0 : 0 < L' := by linarith only [hL']
  have hS₂_ne : S₂.Nonempty := by
    by_contra hSno; rw [Finset.not_nonempty_iff_eq_empty] at hSno; subst hSno
    simp only [unifAvg_empty] at havg
    have hzero : unifAvg (dyadicInterval X) (fun _ ↦ unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁)
      (fun _ ↦ unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂)
        (fun _ ↦ unifAvg S₁ (fun _ ↦ (0 : ℂ))))) = 0 := by simp [unifAvg_def]
    rw [hzero, Complex.zero_re] at havg; linarith only [hδ0, havg]
  let N₂ : ℕ := ⌊2 * X⌋₊
  have hX_le_N₂ : X ≤ (N₂ : ℝ) := le_floor_two_mul hX2
  have hN₂_pos : 1 ≤ N₂ := Nat.floor_pos.mpr (by linarith only [hX2])
  let B₂ : Finset ((ℕ × ℕ) × ℤ) := (intervalIcc T₂ ×ˢ intervalIcc T₂) ×ˢ S₂
  have hB₂_pos : (0 : ℝ) < B₂.card := by
    rw [Finset.card_product, Finset.card_product, card_intervalIcc]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hT₂ hT₂) hS₂_ne.card_pos)
  let fb : ((ℕ × ℕ) × ℤ) → ℤ → ℂ := fun b ↦ diffOpScaled b.2 b.1.1 b.1.2 ψ
  have havg_N₂_B₂ : 2 * (δ / 8) ≤ (B₂.card : ℝ)⁻¹ * ∑ b ∈ B₂,
      (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
        unifAvg S₁ (fun s₁ ↦ diffOpScaled s₁ t₁.1 t₁.2 (fb b) (n : ℤ))))).re := by
    have hrew := unifAvg_five_to_prod (dyadicInterval X) (intervalIcc T₁ ×ˢ intervalIcc T₁)
      (intervalIcc T₂ ×ˢ intervalIcc T₂) S₁ S₂
      (fun n t₁ t₂ s₁ s₂ ↦ diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))
    rw [hrew, unifAvg_re] at havg
    have hb_le : ∀ b ∈ B₂, (1 / 4 : ℝ) *
        (unifAvg (dyadicInterval X) (fun n ↦ unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
          unifAvg S₁ (fun s₁ ↦ diffOpScaled s₁ t₁.1 t₁.2 (fb b) (n : ℤ))))).re ≤
        (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
          unifAvg S₁ (fun s₁ ↦ diffOpScaled s₁ t₁.1 t₁.2 (fb b) (n : ℤ))))).re := fun b _ ↦ by
      rw [unifAvg_re, unifAvg_re, card_intervalIcc]
      exact quarter_dyadic_le_intervalIcc_two hX2 fun n ↦
        unifAvg_S_diffOpScaled_re_nonneg T₁ S₁ (fb b) n
    have hsum_le := Finset.sum_le_sum hb_le; rw [← Finset.mul_sum] at hsum_le
    calc 2 * (δ / 8) = (1 / 4) * δ := by ring
      _ ≤ (1 / 4) * ((B₂.card : ℝ)⁻¹ * ∑ b ∈ B₂, _) := mul_le_mul_of_nonneg_left havg (by norm_num)
      _ = (B₂.card : ℝ)⁻¹ * ((1 / 4) * ∑ b ∈ B₂, _) := by ring
      _ ≤ (B₂.card : ℝ)⁻¹ * ∑ b ∈ B₂, _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have h8_div := eight_div_ratio_le_sq hδ0 hδ16 hL'
  have h8_16 : (L' / (δ / 8)) ^ (8 * L) ≤ (L' / δ) ^ (2 * (8 * L)) :=
    rpow_le_of_div_le (by positivity) hL'0 (by positivity) (by positivity) h8_div
  have h16_C : (L' / δ) ^ (2 * (8 * L)) ≤ (L' / δ) ^ (C * L ^ 2) :=
    ratio_mono_exp hδ0 hδ1 hL' (by dsimp only [C]; nlinarith only [hL])
  have h50_1 : (δ / L') ^ (C * L ^ 2) ≤ ((δ / 8) / L') ^ (50 * L) :=
    (inv_ratio_anti_exp hδ0 hδ1 hL' (by dsimp only [C]; nlinarith only [hL])).trans
      (rpow_inv_le_div_rpow (by positivity) hL'0 hδ0 hL'0 (by positivity) h8_div)
  obtain ⟨q₁, hq₁_1, hq₁_le, hb2_raw⟩ := hfamily hB₂_pos (fun _ _ ↦ hψ.diffOpScaled _ _ _)
    (by positivity) (by linarith only [hδ0, hδ_u]) hL hL' hD₁ hN₂_pos hT₁ hH₁ hS₁_dioph hS₁_diam
    (h8_16.trans (h16_C.trans hD₁_ge)) (h8_16.trans (h16_C.trans hT₁_ge))
    (hTD₁_le.trans (mul_le_mul h50_1 hX_le_N₂ (by linarith only [hX2]) (by positivity)))
    (hH₁_le.trans (mul_le_mul_of_nonneg_right h50_1 (by positivity))) havg_N₂_B₂
  let δ₂ : ℝ := (δ / L') ^ (119 * L)
  have hδ₂_0 : 0 < δ₂ := by positivity
  have hδ₂_u : δ₂ ≤ δ_u := by
    have h1 : δ₂ ≤ (δ / L') ^ (1 : ℝ) := inv_ratio_anti_exp hδ0 hδ1 hL' (by linarith only [hL])
    rw [Real.rpow_one] at h1; exact (h1.trans (div_le_self hδ0.le hL')).trans hδ_u
  let P₁ : Finset (ℕ × ℕ) := intervalIcc H₁ ×ˢ intervalIcc H₁
  have hP₁_pos : (0 : ℝ) < P₁.card := by
    rw [Finset.card_product, card_intervalIcc]; exact Nat.cast_pos.mpr (Nat.mul_pos hH₁ hH₁)
  let gh : ℕ × ℕ → ℤ → ℂ := fun h₁ ↦ diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 ψ
  have hp1_avg_ge : 2 * δ₂ ≤ (P₁.card : ℝ)⁻¹ * ∑ h₁ ∈ P₁,
      (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
        unifAvg S₂ (fun s₂ ↦ diffOpScaled s₂ t₂.1 t₂.2 (gh h₁) (n : ℤ))))).re := by
    have h118 : (δ / L') ^ (118 * L) ≤ ((δ / 8) / L') ^ (59 * L) := by
      rw [show 118 * L = 2 * (59 * L) by ring]
      exact rpow_inv_le_div_rpow (by positivity) hL'0 hδ0 hL'0 (by positivity) h8_div
    have h2 : 2 * δ₂ ≤ (δ / L') ^ (118 * L) := by
      dsimp only [δ₂]; rw [show 119 * L = ((118 : ℝ) + 1) * L by ring]
      exact two_mul_rpow_succ_le hδ0 hδ16 hL hL'
    exact (h2.trans (h118.trans hb2_raw)).trans_eq (b2_u1NormSq_eq_p1_avg N₂ q₁ H₁ T₂ S₂ ψ)
  have h2_div := second_ratio_le hδ0 hδ1 hL hL'
  have h960 : (L' / δ₂) ^ (8 * L) ≤ (L' / δ) ^ (C * L ^ 2) :=
    (rpow_le_of_div_le hδ₂_0 hL'0 (by positivity) (by positivity) h2_div).trans
      (ratio_mono_exp hδ0 hδ1 hL' (by dsimp only [C]; nlinarith only [hL]))
  have h50_2 : (δ / L') ^ (C * L ^ 2) ≤ (δ₂ / L') ^ (50 * L) :=
    (inv_ratio_anti_exp hδ0 hδ1 hL' (by dsimp only [C]; nlinarith only [hL])).trans
      (rpow_inv_le_div_rpow hδ₂_0 hL'0 hδ0 hL'0 (by positivity) h2_div)
  obtain ⟨q₂, hq₂_1, hq₂_le, hp1_raw⟩ := hfamily hP₁_pos (fun _ _ ↦ hψ.diffOpScaled _ _ _)
    hδ₂_0 hδ₂_u hL hL' hD₂ hN₂_pos hT₂ hH₂ hS₂_dioph hS₂_diam
    (h960.trans hD₂_ge) (h960.trans hT₂_ge)
    (hTD₂_le.trans (mul_le_mul h50_2 hX_le_N₂ (by linarith only [hX2]) (by positivity)))
    (hH₂_le.trans (mul_le_mul_of_nonneg_right h50_2 (by positivity))) hp1_avg_ge
  refine ⟨q₁, q₂, hq₁_1, hq₂_1, hq₁_le.trans (h8_16.trans h16_C), hq₂_le.trans h960, ?_⟩
  have h7080 : (δ / L') ^ (C * L ^ 2) ≤ (δ₂ / L') ^ (59 * L) :=
    (inv_ratio_anti_exp hδ0 hδ1 hL' (by dsimp only [C]; nlinarith only [hL])).trans
      (rpow_inv_le_div_rpow hδ₂_0 hL'0 hδ0 hL'0 (by positivity) h2_div)
  exact (h7080.trans hp1_raw).trans_eq (p1_u1NormSq_eq_box_avg N₂ q₁ q₂ H₁ H₂ ψ)

end Papers.arxiv_2511_09365
