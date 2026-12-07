module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.ConstrainedSpectrum
public import Papers.arxiv_2506_05547.SpectralCoercivity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Repaired Lemma 3.3 and Constrained Coercivity (`arXiv:2506.05547`)

This module formalizes the symmetry, kernel, negative direction, nonnegativity, and coercivity
of the unconstrained linearized matrix operator $\mathcal{L}$ (repaired Lemma 3.3,
`\label{2eigenvalues}`, lines 641–647), together with the constrained nonnegativity, simple zero
eigenvalue, and $H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ / $\mathbb{L}^2_{\mathrm{per}}$
coercivity of $\mathcal{L}_\Pi$ on $\{(h', c h'')\}^\perp$ (Section 3.2 Proposition `\ref{leman1}`,
lines 678–782, and `\eqref{positiveL12}`) of
`klein-gordon-cubic4.tex`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05547».l2Inner_lameOpL_symm`, `ker_lameOpL_eq_span`, `lemma_2eigenvalues`:
  symmetry, simple kernel $\ker(\mathcal{L}) = \mathrm{span}\{(h', c h'')\}$, negative
  quadratic-form direction $(f_0, c f_0')$, nonnegativity on $\{(f_0, 0)\}^\perp$, and strict
  $H^1 \times L^2$ coercivity on $\{(f_0, 0), (h', c h'')\}^\perp$ (`\label{2eigenvalues}`).
* `Papers.«arxiv-2506.05547».l2Inner_lameOpL1_coercive_on_zeroMean`,
  `l2Inner_lameOpLPi_eq_lameOpL`, `lameOpLPi_nonneg`, `ker_lameOpLPi_eq_span`,
  `l2Inner_lameOpLPi_coercive`, `l2Inner_lameOpLPi_l2_coercive`, `prop_leman1`:
  Vakhitov–Kolokolov Cauchy–Schwarz coercivity from $D_1 < 0$ giving Section 3.2 Proposition
  `\ref{leman1}`.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 3.2, Lemma 3.3 (`\label{2eigenvalues}`, lines 641–647): `l2Inner_lameOpL_symm`,
    `ker_lameOpL_eq_span`, `lemma_2eigenvalues`.
  * Section 3.2, Proposition `\ref{leman1}` (lines 678–782) and `\eqref{positiveL12}`:
    `lameOpLPi_nonneg`, `ker_lameOpLPi_eq_span`, `l2Inner_lameOpLPi_coercive`,
    `l2Inner_lameOpLPi_l2_coercive`, `prop_leman1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Real Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Local Sobolev & Schur Helpers -/

private theorem dxCLM_toLower_eq' {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (u : HPer L (m₂ + 1)) :
    dxCLM L m₁ (PeriodicSobolev.toLower (Nat.add_le_add_right hle 1) u) =
      PeriodicSobolev.toLower hle (dxCLM L m₂ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private theorem norm_sq_add_le_two' {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [norm_add_le u v, sq_nonneg (‖u‖ - ‖v‖),
    norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]

private theorem norm_hPer1_sq' {L : ℝ} [Fact (0 < L)] (p : HPer L 2) :
    ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 =
      ‖PeriodicSobolev.toL2 p‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 := by
  rw [norm_sq_one_eq_L2_add_periodicGradEnergy, PeriodicSobolev.toL2_toLower,
    ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy, dxCLM_toLower_eq' (by omega : 0 ≤ 1),
    PeriodicSobolev.toL2_toLower]

private theorem norm_toL2_dxCLM_hPer2_le' {L : ℝ} [Fact (0 < L)] (p : HPer L 2) :
    ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ≤ ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ := by
  have hsq : ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 := by
    rw [norm_hPer1_sq']; linarith [sq_nonneg ‖PeriodicSobolev.toL2 p‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private theorem l2Inner_toLower_sub {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 0 ≤ m)
    (u v w : HPer L m) :
    l2Inner L (PeriodicSobolev.toLower hm (u - v)) (PeriodicSobolev.toLower hm w) =
      l2Inner L (PeriodicSobolev.toLower hm u) (PeriodicSobolev.toLower hm w) -
      l2Inner L (PeriodicSobolev.toLower hm v) (PeriodicSobolev.toLower hm w) := by
  simp only [l2Inner_def, map_sub, inner_sub_left]

private theorem l2Inner_toLower_add {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 0 ≤ m)
    (u v w : HPer L m) :
    l2Inner L (PeriodicSobolev.toLower hm (u + v)) (PeriodicSobolev.toLower hm w) =
      l2Inner L (PeriodicSobolev.toLower hm u) (PeriodicSobolev.toLower hm w) +
      l2Inner L (PeriodicSobolev.toLower hm v) (PeriodicSobolev.toLower hm w) := by
  simp only [l2Inner_def, map_add, inner_add_left]

private theorem l2Inner_toLower_smul {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 0 ≤ m)
    (r : ℝ) (u w : HPer L m) :
    l2Inner L (PeriodicSobolev.toLower hm (r • u)) (PeriodicSobolev.toLower hm w) =
      r * l2Inner L (PeriodicSobolev.toLower hm u) (PeriodicSobolev.toLower hm w) := by
  simp only [l2Inner_def, map_smul, inner_smul_left, RCLike.conj_to_real]

private theorem l2Inner_toLower_self {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 0 ≤ m)
    (u : HPer L m) :
    l2Inner L (PeriodicSobolev.toLower hm u) (PeriodicSobolev.toLower hm u) =
      ‖PeriodicSobolev.toL2 u‖ ^ 2 := by
  rw [l2Inner_def, PeriodicSobolev.toL2_toLower, real_inner_self_eq_norm_sq]

private theorem l2Inner_lameOpL1_split_f1' {L k : ℝ} [Fact (0 < L)] (hk2 : k ^ 2 < 1)
    (p : HPer L 2) (β : ℝ) :
    l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) =
      l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2)
          (p - β • lameFun1HPer2 L k hk2))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (p - β • lameFun1HPer2 L k hk2)) := by
  set f₁ := lameFun1HPer2 L k hk2; set w := p - β • f₁
  have hp_eq : p = w + β • f₁ := by simp [w]
  have hop : lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) p =
      lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) w := by
    rw [hp_eq, lameOpL1_add, lameOpL1_smul, lameOpL1_lameFun1HPer2, smul_zero, add_zero]
  have hsym := l2Inner_lameOpL1_symm (snoidalOmega L k) (snoidalWaveCMap L k hk2) w f₁
  rw [lameOpL1_lameFun1HPer2, show l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w) 0 = 0
    from by simp [l2Inner_def]] at hsym
  rw [hop, hp_eq, l2Inner_def, map_add, map_smul, map_add, map_smul, inner_add_right,
    inner_smul_right, ← l2Inner_def, ← l2Inner_def, hsym, mul_zero, add_zero]

private theorem norm_sq_le_of_orth_f1' {L k : ℝ} [Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) (c : ℝ) :
    ∃ C > 0, ∀ (p p_rem : HPer L 2) (q : HPer L 1) (β : ℝ),
      p = β • lameFun1HPer2 L k (by nlinarith) + p_rem →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_rem)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) = 0 →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) q)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            (c • lameFun1DerivHPer1 L k (by nlinarith))) = 0 →
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2 ≤
        C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
          ‖PeriodicSobolev.toL2 q - c • PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set f₁ := lameFun1HPer2 L k hk2; set f₁' := lameFun1DerivHPer1 L k hk2
  have hf1_pos : 0 < ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    simpa only [PeriodicSobolev.toL2_toLower] using (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
  let D := ‖PeriodicSobolev.toL2 f₁‖ ^ 2 + c ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let M₁ := 2 * (c ^ 2 + c ^ 4) * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 / D ^ 2 + 1
  let C₂ := 2 * M₁ * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁‖ ^ 2 + 2
  let C := (1 + 2 * c ^ 2) * C₂ + 2
  refine ⟨C, by dsimp [C, C₂, M₁]; positivity, fun p p_rem q β hp hrem horth ↦ ?_⟩
  let r := PeriodicSobolev.toL2 q - c • PeriodicSobolev.toL2 (dxCLM L 1 p)
  let Np := ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 + ‖r‖ ^ 2
  have hNp : 0 ≤ Np := by dsimp [Np]; positivity
  have hdxp : PeriodicSobolev.toL2 (dxCLM L 1 p) =
      β • PeriodicSobolev.toL2 f₁' + PeriodicSobolev.toL2 (dxCLM L 1 p_rem) := by
    rw [hp, map_add, map_smul, map_add, map_smul, ← lameFun1DerivHPer1_def]
  have hq_eq : PeriodicSobolev.toL2 q =
      r + c • (β • PeriodicSobolev.toL2 f₁' + PeriodicSobolev.toL2 (dxCLM L 1 p_rem)) := by
    dsimp only [r]; rw [← hdxp]; abel
  have h1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = β * ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    rw [hp, l2Inner_def, map_add, map_smul, map_add, map_smul, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
      real_inner_self_eq_norm_sq, ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) p_rem,
      ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) f₁, ← l2Inner_def, hrem, add_zero]
  have h2 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) q)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • f₁')) =
      c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ + β * (c ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2) +
        c ^ 2 * ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ := by
    rw [l2Inner_def, map_smul, map_smul, PeriodicSobolev.toL2_toLower,
      PeriodicSobolev.toL2_toLower, hq_eq, inner_smul_right, inner_add_left, inner_smul_left,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]; ring
  have hβD : β * D = -(c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ +
      c ^ 2 * ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ) := by
    rw [h1, h2] at horth; dsimp only [D]; linarith
  have hcs1 : ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 := by
    simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
      (abs_real_inner_le_norm r (PeriodicSobolev.toL2 f₁'))
  have hcs2 : ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 :=
    calc ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2
        ≤ (‖PeriodicSobolev.toL2 (dxCLM L 1 p_rem)‖ * ‖PeriodicSobolev.toL2 f₁'‖) ^ 2 := by
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (abs_real_inner_le_norm _ _)
      _ ≤ (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ * ‖PeriodicSobolev.toL2 f₁'‖) ^ 2 :=
          by gcongr; exact norm_toL2_dxCLM_hPer2_le' p_rem
      _ = _ := by ring
  have hβ_sq : β ^ 2 ≤ M₁ * Np := by
    have hsq0 : (β * D) ^ 2 ≤ 2 * (c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ) ^ 2 +
        2 * (c ^ 2 *
          ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ) ^ 2 := by
      rw [hβD, neg_sq]; linarith [sq_nonneg (c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ -
        c ^ 2 * ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ)]
    have hsq : β ^ 2 * D ^ 2 ≤ 2 * (c ^ 2 + c ^ 4) * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 * Np := by
      have h1' : β ^ 2 * D ^ 2 ≤ 2 * c ^ 2 * (‖r‖ ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2) +
          2 * c ^ 4 * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 *
            ‖PeriodicSobolev.toL2 f₁'‖ ^ 2) := by
        calc β ^ 2 * D ^ 2 = (β * D) ^ 2 := by ring
          _ ≤ 2 * c ^ 2 * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 + 2 * c ^ 4 *
                ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 :=
              by linear_combination hsq0
          _ ≤ _ := by gcongr
      dsimp only [Np]
      linarith [show 0 ≤ 2 * c ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 *
          ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 by positivity,
        show 0 ≤ 2 * c ^ 4 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 * ‖r‖ ^ 2 by positivity]
    have hdiv : β ^ 2 ≤ (M₁ - 1) * Np := by
      dsimp only [M₁]; rw [add_sub_cancel_right, ← mul_div_right_comm,
        le_div_iff₀ (sq_pos_of_pos hD_pos)]; exact hsq
    linarith
  have hp_bd : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 ≤ C₂ * Np := by
    have h1' := norm_sq_add_le_two' (β • PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1'
    calc ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2
        = ‖β • PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁ +
            PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 := by
          rw [hp, map_add, map_smul]
      _ ≤ 2 * (β ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁‖ ^ 2) +
            2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 := h1'
      _ ≤ 2 * (M₁ * Np * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁‖ ^ 2) + 2 * Np := by
          gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      _ = C₂ * Np := by dsimp [C₂]; ring
  have hq_bd : ‖PeriodicSobolev.toL2 q‖ ^ 2 ≤
      2 * Np + 2 * c ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 := by
    have h1' := norm_sq_add_le_two' r (c • PeriodicSobolev.toL2 (dxCLM L 1 p))
    rw [show r + c • PeriodicSobolev.toL2 (dxCLM L 1 p) = PeriodicSobolev.toL2 q from by
        dsimp [r]; abel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1'
    have hdx := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_toL2_dxCLM_hPer2_le' p)
    have hr_le : ‖r‖ ^ 2 ≤ Np := le_add_of_nonneg_left (sq_nonneg _)
    have hdx_le : 2 * c ^ 2 * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 ≤
        2 * c ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdx (by positivity)
    linarith
  calc ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2
      ≤ (1 + 2 * c ^ 2) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 + 2 * Np := by
        linarith
    _ ≤ (1 + 2 * c ^ 2) * (C₂ * Np) + 2 * Np := by gcongr
    _ = C * Np := by dsimp [C]; ring

/-! ### 2. Unconstrained Operator $\mathcal{L}$ Symmetry, Kernel, and Repaired Lemma 3.3 -/

/-- Symmetry of the linearized matrix operator `lameOpL` in
$\mathbb{L}^2_{\mathrm{per}}([0, L])$. -/
theorem l2Inner_lameOpL_symm (L c : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq₁ pq₂ : HPer L 2 × HPer L 1) :
    l2Inner L (lameOpL L c h pq₁).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₂.1) +
      l2Inner L (lameOpL L c h pq₁).2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq₂.2) =
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₁.1) (lameOpL L c h pq₂).1 +
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq₁.2) (lameOpL L c h pq₂).2 := by
  have h1 := l2Inner_lameOpL1_symm 1 h pq₁.1 pq₂.1
  have hsk1 := inner_toL2_dxCLM_skew pq₁.2 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq₂.1)
  have hsk2 := inner_toL2_dxCLM_skew (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq₁.1) pq₂.2
  rw [dxCLM_toLower_eq' (by omega : 0 ≤ 1), PeriodicSobolev.toL2_toLower,
    PeriodicSobolev.toL2_toLower] at hsk1 hsk2
  simp only [lameOpL_apply] at h1 ⊢
  simp_rw [l2Inner_def] at h1 ⊢
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, dxCLM_toLower_eq' (by omega : 0 ≤ 1),
    PeriodicSobolev.toL2_toLower] at h1 ⊢
  rw [h1, hsk1, hsk2]
  ring

/-- $(h', c h'')$ belongs to $\ker(\mathcal{L})$ when $1 - c^2 = \mathrm{snoidalOmega}\ L\ k$. -/
theorem lameOpL_lameFun1_eq_zero {L k c : ℝ} [Fact (0 < L)] (hk2 : k ^ 2 < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    lameOpL L c (snoidalWaveCMap L k hk2)
      (lameFun1HPer2 L k hk2, c • lameFun1DerivHPer1 L k hk2) = (0, 0) := by
  have hker1 := lameOpL1_lameFun1HPer2 L k hk2
  have hcomp1 : lameOpL1 L 1 (snoidalWaveCMap L k hk2) (lameFun1HPer2 L k hk2) +
      c • dxCLM L 0 (c • lameFun1DerivHPer1 L k hk2) = 0 := by
    rw [← hker1, lameOpL1_apply, lameOpL1_apply, lameFun1DerivHPer1_def, map_smul, hω]
    module
  have hcomp2 : (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (lameFun1HPer2 L k hk2)) +
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • lameFun1DerivHPer1 L k hk2) = 0 := by
    rw [dxCLM_toLower_eq' (by omega : 0 ≤ 1), ← lameFun1DerivHPer1_def, map_smul]
    module
  exact Prod.ext (by simpa only [lameOpL_apply] using hcomp1)
    (by simpa only [lameOpL_apply] using hcomp2)

/-- Exact kernel characterization $\ker(\mathcal{L}) = \mathrm{span}\{(h', c h'')\}$ in
$H^2_{\mathrm{per}}([0, L]) \times H^1_{\mathrm{per}}([0, L])$ (`\label{2eigenvalues}`). -/
theorem ker_lameOpL_eq_span {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) (pq : HPer L 2 × HPer L 1) :
    lameOpL L c (snoidalWaveCMap L k (by nlinarith)) pq = (0, 0) ↔
      ∃ α : ℝ, pq = α • (lameFun1HPer2 L k (by nlinarith),
        c • lameFun1DerivHPer1 L k (by nlinarith)) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  refine ⟨fun hpq ↦ ?_, ?_⟩
  · have h1 : lameOpL1 L 1 (snoidalWaveCMap L k hk2) pq.1 + c • dxCLM L 0 pq.2 = 0 := by
      simpa only [lameOpL_apply] using congrArg Prod.fst hpq
    have h2 : (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1) +
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2 = 0 := by
      simpa only [lameOpL_apply] using congrArg Prod.snd hpq
    have hq_eq : pq.2 = c • dxCLM L 1 pq.1 := by
      apply PeriodicSobolev.toLower_injective (by omega : 0 ≤ 1)
      rw [map_smul, ← dxCLM_toLower_eq' (by omega : 0 ≤ 1)]
      have hsub := eq_neg_of_add_eq_zero_right h2
      simpa only [neg_smul, neg_neg] using hsub
    have hp_ker : lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) pq.1 = 0 := by
      rw [← h1, lameOpL1_apply, lameOpL1_apply, hq_eq, map_smul, hω]
      module
    obtain ⟨α, hα⟩ := (ker_lameOpL1_eq_span hk0 hk1 pq.1).1 hp_ker
    refine ⟨α, Prod.ext hα ?_⟩
    rw [Prod.smul_snd, hq_eq, hα, map_smul, smul_comm c α, ← lameFun1DerivHPer1_def]
  · rintro ⟨α, rfl⟩
    simp only [Prod.smul_mk]
    have hker := lameOpL_lameFun1_eq_zero (L := L) hk2 hω
    have h1 : (lameOpL L c (snoidalWaveCMap L k hk2)
        (lameFun1HPer2 L k hk2, c • lameFun1DerivHPer1 L k hk2)).1 = 0 := congrArg Prod.fst hker
    have h2 : (lameOpL L c (snoidalWaveCMap L k hk2)
        (lameFun1HPer2 L k hk2, c • lameFun1DerivHPer1 L k hk2)).2 = 0 := congrArg Prod.snd hker
    simp only [lameOpL_apply] at h1 h2
    ext1
    · have h1s : α • (lameOpL1 L 1 (snoidalWaveCMap L k hk2) (lameFun1HPer2 L k hk2) +
          c • c • dxCLM L 0 (lameFun1DerivHPer1 L k hk2)) = 0 := by
        rw [← map_smul (dxCLM L 0) c (lameFun1DerivHPer1 L k hk2), h1, smul_zero]
      simp only [lameOpL_apply, lameOpL1_smul, map_smul]
      rw [← h1s]; module
    · have h2s : α • ((-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
            (lameFun1HPer2 L k hk2)) +
          c • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (lameFun1DerivHPer1 L k hk2)) = 0 := by
        rw [← map_smul (PeriodicSobolev.toLower (by omega : 0 ≤ 1)) c
          (lameFun1DerivHPer1 L k hk2), h2, smul_zero]
      simp only [lameOpL_apply, map_smul]
      rw [← h2s]; module

/-- Negative direction $(f_0, c f_0')$ for $\mathcal{L}$ when
$1 - c^2 = \mathrm{snoidalOmega}\ L\ k$. -/
theorem l2Inner_lameOpL_neg_dir {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    let f₀ := lameFun0HPer2 L k (by nlinarith)
    let q₀ := c • dxCLM L 1 f₀
    l2Inner L (lameOpL L c (snoidalWaveCMap L k (by nlinarith)) (f₀, q₀)).1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) +
      l2Inner L (lameOpL L c (snoidalWaveCMap L k (by nlinarith)) (f₀, q₀)).2
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) q₀) < 0 := by
  intro f₀ q₀
  have hk2 : k ^ 2 < 1 := by nlinarith
  rw [l2Inner_lameOpL_eq_lameOpL1_add_norm_sq, ← hω,
    show PeriodicSobolev.toL2 q₀ - c • PeriodicSobolev.toL2 (dxCLM L 1 f₀) = 0 by
      simp [q₀], norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  exact (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.2.2

/-- Nonnegativity of $\mathcal{L}$ on $\{(f_0, 0)\}^\perp$ and strict $H^1 \times L^2$ coercivity on
$\{(f_0, 0), (h', c h'')\}^\perp$ (`\label{2eigenvalues}`). -/
theorem l2Inner_lameOpL_coercive_on_orth {L k c : ℝ} [Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) (hω : snoidalOmega L k = 1 - c ^ 2) :
    (∀ pq : HPer L 2 × HPer L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) = 0 →
      0 ≤ l2Inner L (lameOpL L c (snoidalWaveCMap L k (by nlinarith)) pq).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
        l2Inner L (lameOpL L c (snoidalWaveCMap L k (by nlinarith)) pq).2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)) ∧
    (∃ C > 0, ∀ pq : HPer L 2 × HPer L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) = 0 →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            (c • lameFun1DerivHPer1 L k (by nlinarith))) = 0 →
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2‖ ^ 2) ≤
        l2Inner L (lameOpL L c (snoidalWaveCMap L k (by nlinarith)) pq).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
        l2Inner L (lameOpL L c (snoidalWaveCMap L k (by nlinarith)) pq).2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set f₀ := lameFun0HPer2 L k hk2; set f₁ := lameFun1HPer2 L k hk2
  have hf1_pos : 0 < ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    simpa only [PeriodicSobolev.toL2_toLower] using (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
  obtain ⟨γ₁, hγ₁, hcoer₁⟩ := l2Inner_lameOpL1_hPer1_coercive_on_orth (L := L) hk0 hk1
  obtain ⟨C_n, hC_n, hnorm_le⟩ := norm_sq_le_of_orth_f1' (L := L) hk0 hk1 c
  have hf01_orth := l2Inner_lameFun0_lameFun1_eq_zero L hk0 hk1
  have hrem_quad (pq : HPer L 2 × HPer L 1)
      (hp0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0) :
      let β := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
      let p_rem := pq.1 - β • f₁
      min γ₁ 1 * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖ ^ 2) ≤
        l2Inner L (lameOpL L c (snoidalWaveCMap L k hk2) pq).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
        l2Inner L (lameOpL L c (snoidalWaveCMap L k hk2) pq).2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2) ∧
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_rem)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0 := by
    intro β p_rem
    have hrem_f1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_rem)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0 := by
      rw [show p_rem = pq.1 - β • f₁ from rfl, l2Inner_toLower_sub, l2Inner_toLower_smul,
        l2Inner_toLower_self]
      dsimp only [β]; rw [div_mul_cancel₀ _ hf1_pos.ne', sub_self]
    have hrem_f0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_rem)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
      have h10 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
        rw [l2Inner_def, real_inner_comm, ← l2Inner_def]; exact hf01_orth
      rw [show p_rem = pq.1 - β • f₁ from rfl, l2Inner_toLower_sub, l2Inner_toLower_smul, hp0,
        h10, mul_zero, sub_zero]
    have h1 := hcoer₁ p_rem hrem_f0 hrem_f1
    have hsplit := l2Inner_lameOpL1_split_f1' (L := L) hk2 pq.1 β
    rw [l2Inner_lameOpL_eq_lameOpL1_add_norm_sq, ← hω, hsplit]
    have hm1 : min γ₁ 1 ≤ γ₁ := min_le_left _ _
    have hm2 : min γ₁ 1 ≤ 1 := min_le_right _ _
    refine ⟨?_, hrem_f1⟩
    nlinarith [sq_nonneg ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖,
      sq_nonneg ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖]
  refine ⟨fun pq hp0 ↦ ?_, ⟨min γ₁ 1 / C_n, div_pos (lt_min hγ₁ zero_lt_one) hC_n,
    fun pq hp0 horth ↦ ?_⟩⟩
  · have hm := (hrem_quad pq hp0).1
    have hmin_nn : 0 ≤ min γ₁ 1 := (lt_min hγ₁ zero_lt_one).le
    exact (mul_nonneg hmin_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hm
  · set β := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
    set p_rem := pq.1 - β • f₁
    obtain ⟨hm, hrem_f1⟩ := hrem_quad pq hp0
    have hp_split : pq.1 = β • f₁ + p_rem := by simp [p_rem]
    have hn := hnorm_le pq.1 p_rem pq.2 β hp_split hrem_f1 horth
    calc (min γ₁ 1 / C_n) * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1‖ ^ 2 +
            ‖PeriodicSobolev.toL2 pq.2‖ ^ 2)
        ≤ (min γ₁ 1 / C_n) * (C_n * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
            ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hn (div_nonneg (lt_min hγ₁ zero_lt_one).le hC_n.le)
      _ = min γ₁ 1 * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
            ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1)‖ ^ 2) := by
          field_simp [hC_n.ne']
      _ ≤ _ := hm

/-- Repaired **Lemma 3.3 (`\label{2eigenvalues}`, lines 641–647)**: for $L > 0$, $k \in (0, 1)$,
and speed $c$ with $1 - c^2 = \mathrm{snoidalOmega}\ L\ k$, the unconstrained linearized operator
$\mathcal{L}$ in `\eqref{matrixop313}`:
1. is symmetric on $H^2_{\mathrm{per}}([0, L]) \times H^1_{\mathrm{per}}([0, L])$;
2. has a negative quadratic-form direction $(f_0, c f_0')$;
3. has one-dimensional kernel $\ker(\mathcal{L}) = \mathrm{span}\{(h', c h'')\}$;
4. has positive semidefinite quadratic form on $\{(f_0, 0)\}^\perp$;
5. is strictly coercive in $H^1_{\mathrm{per}} \times L^2_{\mathrm{per}}$ (and hence in
   $\mathbb{L}^2_{\mathrm{per}}$) on $\{(f_0, 0), (h', c h'')\}^\perp$.

(Note: the unamended wording in `\label{2eigenvalues}` claiming that $\mathcal{L}$ has discrete
spectrum everywhere is false due to essential spectrum $\{1 - c^2\}$; see
`Papers.«arxiv-2506.05547».Errata`.) -/
theorem lemma_2eigenvalues {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    let h := snoidalWaveCMap L k (by nlinarith)
    let f₀ := lameFun0HPer2 L k (by nlinarith)
    let f₁ := lameFun1HPer2 L k (by nlinarith)
    let f₁' := lameFun1DerivHPer1 L k (by nlinarith)
    (∀ pq₁ pq₂ : HPer L 2 × HPer L 1,
      l2Inner L (lameOpL L c h pq₁).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₂.1) +
        l2Inner L (lameOpL L c h pq₁).2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq₂.2) =
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₁.1) (lameOpL L c h pq₂).1 +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq₁.2) (lameOpL L c h pq₂).2) ∧
    (l2Inner L (lameOpL L c h (f₀, c • dxCLM L 1 f₀)).1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) +
      l2Inner L (lameOpL L c h (f₀, c • dxCLM L 1 f₀)).2
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • dxCLM L 1 f₀)) < 0) ∧
    (∀ pq : HPer L 2 × HPer L 1,
      lameOpL L c h pq = (0, 0) ↔ ∃ α : ℝ, pq = α • (f₁, c • f₁')) ∧
    (∀ pq : HPer L 2 × HPer L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 →
      0 ≤ l2Inner L (lameOpL L c h pq).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
        l2Inner L (lameOpL L c h pq).2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)) ∧
    (∃ C > 0, ∀ pq : HPer L 2 × HPer L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • f₁')) = 0 →
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2‖ ^ 2) ≤
        l2Inner L (lameOpL L c h pq).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1) +
        l2Inner L (lameOpL L c h pq).2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)) := by
  have ⟨hnn, hcoer⟩ := l2Inner_lameOpL_coercive_on_orth hk0 hk1 hω
  exact ⟨l2Inner_lameOpL_symm L c _, l2Inner_lameOpL_neg_dir hk0 hk1 hω,
    fun pq ↦ ker_lameOpL_eq_span hk0 hk1 hω pq, hnn, hcoer⟩

/-! ### 3. Vakhitov–Kolokolov Cauchy–Schwarz Coercivity and Proposition 3.4 (`\label{leman1}`) -/

/-- Pairing with `periodicFluctProj 1 L 0 v` against a zero-mean function equals pairing with
`v`. -/
theorem l2Inner_periodicFluctProj_left {L : ℝ} [Fact (0 < L)] (v w : L2Per L)
    (hw : IsPeriodicZeroMean (PeriodicSobolev.toL2 w)) :
    l2Inner L (periodicFluctProj 1 L 0 v) w = l2Inner L v w := by
  rw [l2Inner_def, l2Inner_def, UnitAddTorus.toL2_periodicFluctProj]
  exact UnitAddTorus.inner_periodicFluctProjL2_eq_of_zeroMean Fact.out (PeriodicSobolev.toL2 v) hw

/-- The $\mathbb{L}^2_{\mathrm{per}}$ quadratic form of $\mathcal{L}_\Pi$ on
$H^2_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$ coincides with that of $\mathcal{L}$. -/
theorem l2Inner_lameOpLPi_eq_lameOpL {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) (pq₁ pq₂ : HPerM L 2 × HPerM L 1) :
    l2Inner L (lameOpLPi L c h pq₁).1.1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₂.1.1) +
      l2Inner L (lameOpLPi L c h pq₁).2.1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq₂.2.1) =
      l2Inner L (lameOpL L c h (pq₁.1.1, pq₁.2.1)).1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₂.1.1) +
      l2Inner L (lameOpL L c h (pq₁.1.1, pq₁.2.1)).2
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq₂.2.1) := by
  have hp2_zm : IsPeriodicZeroMean
      (PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq₂.1.1)) := by
    rw [PeriodicSobolev.toL2_toLower]
    exact (mem_periodicZeroMeanSubspace_iff pq₂.1.1).1 pq₂.1.2
  simp only [lameOpLPi_apply]
  rw [l2Inner_periodicFluctProj_left _ _ hp2_zm]

/-- Vakhitov–Kolokolov positivity and $H^1_{\mathrm{per}}$ remainder coercivity for $\mathcal{L}_1$
on all zero-mean functions $p \in H^2_{\mathrm{per}, m}([0, L])$, deduced from $D_1 < 0$ via
Cauchy–Schwarz on $\{f_0, h'\}^\perp$. -/
theorem l2Inner_lameOpL1_coercive_on_zeroMean {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    let h := snoidalWaveCMap L k (by nlinarith)
    let f₁ := lameFun1HPer2 L k (by nlinarith)
    ∃ κ > 0, ∀ p : HPer L 2,
      IsPeriodicZeroMean (PeriodicSobolev.toL2 p) →
      let β := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
      κ * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (p - β • f₁)‖ ^ 2 ≤
        l2Inner L (lameOpL1 L (snoidalOmega L k) h p)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set ω := snoidalOmega L k
  set h := snoidalWaveCMap L k hk2
  set f₀ := lameFun0HPer2 L k hk2
  set f₁ := lameFun1HPer2 L k hk2
  set ftilde := lameInverseOneHPer2 L k hk2
  have hf0_norm : 0 < ‖PeriodicSobolev.toL2 f₀‖ ^ 2 := by
    simpa only [PeriodicSobolev.toL2_toLower] using (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).1
  have hf1_norm : 0 < ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    simpa only [PeriodicSobolev.toL2_toLower] using (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
  have hf01_orth := l2Inner_lameFun0_lameFun1_eq_zero L hk0 hk1
  have hlame_sym := l2Inner_lameOpL1_symm (L := L) ω h
  let Q : HPer L 2 → HPer L 2 → ℝ := fun u v ↦
    l2Inner L (lameOpL1 L ω h u) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v)
  have hQ_symm (u v : HPer L 2) : Q u v = Q v u := by
    dsimp only [Q]
    rw [hlame_sym u v, l2Inner_def, real_inner_comm, ← l2Inner_def]
  have hQ_add_left (u₁ u₂ v : HPer L 2) : Q (u₁ + u₂) v = Q u₁ v + Q u₂ v := by
    simp only [Q, lameOpL1_add, l2Inner_def, map_add, inner_add_left]
  have hQ_smul_left (r : ℝ) (u v : HPer L 2) : Q (r • u) v = r * Q u v := by
    simp only [Q, lameOpL1_smul, l2Inner_def, map_smul, inner_smul_left, RCLike.conj_to_real]
  have hQ_f1_left (v : HPer L 2) : Q f₁ v = 0 := by
    dsimp only [Q, ω, h, f₁]
    rw [lameOpL1_lameFun1HPer2, l2Inner_def, map_zero, inner_zero_left]
  have hQ_f1_right (u : HPer L 2) : Q u f₁ = 0 := by rw [hQ_symm, hQ_f1_left]
  have hQ_f0_left (v : HPer L 2) :
      Q f₀ v = lameEig0 k * l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v) := by
    dsimp only [Q, ω, h, f₀]
    rw [lameOpL1_lameFun0HPer2, l2Inner_def, map_smul, real_inner_smul_left, ← l2Inner_def]
  have hQ_f0_right (u : HPer L 2) :
      Q u f₀ = lameEig0 k * l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) := by
    rw [hQ_symm, hQ_f0_left, l2Inner_def, real_inner_comm, ← l2Inner_def]
  let α₀ : ℝ := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ftilde)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) / ‖PeriodicSobolev.toL2 f₀‖ ^ 2
  let β₀ : ℝ := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ftilde)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
  let ft_perp : HPer L 2 := ftilde - α₀ • f₀ - β₀ • f₁
  have hft_f0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ft_perp)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
    have h10 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
      rw [l2Inner_def, real_inner_comm, ← l2Inner_def]; exact hf01_orth
    rw [show ft_perp = ftilde - α₀ • f₀ - β₀ • f₁ from rfl, l2Inner_toLower_sub,
      l2Inner_toLower_sub, l2Inner_toLower_smul, l2Inner_toLower_smul, l2Inner_toLower_self, h10]
    dsimp only [α₀]; rw [div_mul_cancel₀ _ hf0_norm.ne']; ring
  have hft_f1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ft_perp)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0 := by
    rw [show ft_perp = ftilde - α₀ • f₀ - β₀ • f₁ from rfl, l2Inner_toLower_sub,
      l2Inner_toLower_sub, l2Inner_toLower_smul, l2Inner_toLower_smul, l2Inner_toLower_self,
      hf01_orth]
    dsimp only [β₀]; rw [div_mul_cancel₀ _ hf1_norm.ne']; ring
  have hα₀_ne : α₀ ≠ 0 := by
    have hf0_1 : 0 < l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀)
        (l2ConstOne L) := by
      rw [toLower_lameFun0HPer2, l2Inner_l2PerOfPeriodic_constOne]
      exact intervalIntegral.integral_pos hL.out (continuous_snoidalAndLame L k).2.1.continuousOn
        (fun x _ ↦ (lameFun0_pos L hk0 hk1 x).le)
        ⟨0, ⟨le_rfl, hL.out.le⟩, lameFun0_pos L hk0 hk1 0⟩
    have hinv : l2Inner L (lameOpL1 L ω h ftilde)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) =
        lameEig0 k * l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ftilde)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) := by
      dsimp only [ω, h, f₀, ftilde]
      rw [hlame_sym, lameOpL1_lameFun0HPer2, l2Inner_def, map_smul, real_inner_smul_right,
        ← l2Inner_def]
    rw [lameOpL1_lameInverseOneHPer2 hk0 hk1, l2Inner_def, real_inner_comm, ← l2Inner_def]
      at hinv
    intro hα0
    have hprod_z : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) ftilde)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
      dsimp only [α₀] at hα0
      exact (div_eq_zero_iff.1 hα0).resolve_right hf0_norm.ne'
    rw [hprod_z, mul_zero] at hinv; linarith [hf0_1]
  have hadd_r (u v₁ v₂ : HPer L 2) : Q u (v₁ + v₂) = Q u v₁ + Q u v₂ := by
    rw [hQ_symm, hQ_add_left, hQ_symm v₁ u, hQ_symm v₂ u]
  have hsmul_r (r : ℝ) (u v : HPer L 2) : Q u (r • v) = r * Q u v := by
    rw [hQ_symm, hQ_smul_left, hQ_symm v u]
  let A : ℝ := -lameEig0 k * α₀ ^ 2 * ‖PeriodicSobolev.toL2 f₀‖ ^ 2
  have hA_pos : 0 < A := by
    have hl0 : 0 < -lameEig0 k := by linarith [lameEig0_neg hk0 hk1]
    dsimp only [A]; exact mul_pos (mul_pos hl0 (sq_pos_of_ne_zero hα₀_ne)) hf0_norm
  let B : ℝ := Q ft_perp ft_perp
  have hD₁_eq : lameVakhitovD1 L k hk2 = -A + B := by
    have hD₁_Q : lameVakhitovD1 L k hk2 = Q ftilde ftilde := by
      rw [lameVakhitovD1_def, ← lameOpL1_lameInverseOneHPer2 (L := L) hk0 hk1, l2Inner_def,
        real_inner_comm, ← l2Inner_def]
    have hft_eq : ftilde = α₀ • f₀ + β₀ • f₁ + ft_perp := by simp [ft_perp]
    have hQ_f0_ft : Q f₀ ft_perp = 0 := by rw [hQ_f0_left, l2Inner_def, real_inner_comm,
      ← l2Inner_def, hft_f0, mul_zero]
    have hQ_ft_f0 : Q ft_perp f₀ = 0 := by rw [hQ_symm, hQ_f0_ft]
    have hQ_f0_f0 : Q f₀ f₀ = lameEig0 k * ‖PeriodicSobolev.toL2 f₀‖ ^ 2 := by
      dsimp only [Q]; simpa only [PeriodicSobolev.toL2_toLower] using
        (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.2.1
    rw [hD₁_Q, hft_eq]
    simp only [hQ_add_left, hadd_r, hQ_smul_left, hsmul_r, hQ_f1_left, hQ_f1_right, hQ_f0_ft,
      hQ_ft_f0, hQ_f0_f0]
    dsimp only [A, B]; ring
  have hD₁_neg : lameVakhitovD1 L k hk2 < 0 := lameVakhitovD1_neg hk0 hk1
  have hgap : 0 < -lameVakhitovD1 L k hk2 := by linarith
  have hB_lt_A : B < A := by linarith
  obtain ⟨γ₀, hγ₀, hcoer₀⟩ := l2Inner_lameOpL1_coercive_on_orth (L := L) hk0 hk1
  obtain ⟨γ₁, hγ₁, hcoer₁⟩ := l2Inner_lameOpL1_hPer1_coercive_on_orth (L := L) hk0 hk1
  have hB_nn : 0 ≤ B := (mul_nonneg hγ₀.le (sq_nonneg _)).trans (hcoer₀ ft_perp hft_f0 hft_f1)
  have hcs_Q (u v : HPer L 2)
      (hu0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0)
      (hu1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0)
      (hv0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0)
      (hv1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0) :
      Q u v ^ 2 ≤ Q u u * Q v v := by
    have hQu : 0 ≤ Q u u := (mul_nonneg hγ₀.le (sq_nonneg _)).trans (hcoer₀ u hu0 hu1)
    have hQv : 0 ≤ Q v v := (mul_nonneg hγ₀.le (sq_nonneg _)).trans (hcoer₀ v hv0 hv1)
    have hquad_exp (t s : ℝ) :
        Q (t • u + s • v) (t • u + s • v) =
          t ^ 2 * Q u u + 2 * t * s * Q u v + s ^ 2 * Q v v := by
      rw [hQ_add_left, hadd_r, hadd_r, hQ_smul_left, hQ_smul_left, hQ_smul_left, hQ_smul_left,
        hsmul_r, hsmul_r, hsmul_r, hsmul_r, hQ_symm v u]
      ring
    have hnonneg_comb (t s : ℝ) :
        0 ≤ t ^ 2 * Q u u + 2 * t * s * Q u v + s ^ 2 * Q v v := by
      have hor0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (t • u + s • v))
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
        rw [l2Inner_toLower_add, l2Inner_toLower_smul, l2Inner_toLower_smul, hu0, hv0]; ring
      have hor1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (t • u + s • v))
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0 := by
        rw [l2Inner_toLower_add, l2Inner_toLower_smul, l2Inner_toLower_smul, hu1, hv1]; ring
      rw [← hquad_exp t s]
      exact (mul_nonneg hγ₀.le (sq_nonneg _)).trans (hcoer₀ (t • u + s • v) hor0 hor1)
    by_cases hzv : Q v v = 0
    · have huv0 : Q u v = 0 := by
        by_contra hne
        have hbad := hnonneg_comb 1 (-(Q u u + 1) / (2 * Q u v))
        have hc : 1 ^ 2 * Q u u + 2 * 1 * (-(Q u u + 1) / (2 * Q u v)) * Q u v +
            (-(Q u u + 1) / (2 * Q u v)) ^ 2 * Q v v = -1 := by
          rw [hzv]; field_simp [hne]; ring
        linarith
      rw [huv0, hzv]; norm_num
    · have hpos_v : 0 < Q v v := lt_of_le_of_ne hQv (Ne.symm hzv)
      have hbad := hnonneg_comb (Q v v) (-Q u v)
      have hc : (Q v v) ^ 2 * Q u u + 2 * Q v v * (-Q u v) * Q u v + (-Q u v) ^ 2 * Q v v =
          Q v v * (Q u u * Q v v - Q u v ^ 2) := by ring
      rw [hc] at hbad
      linarith [(mul_nonneg_iff_of_pos_left hpos_v).1 hbad]
  let M_a : ℝ := B / ((-lameEig0 k) * ‖PeriodicSobolev.toL2 f₀‖ ^ 2 * A)
  have hMa_nn : 0 ≤ M_a := by
    have hl0 : 0 < -lameEig0 k := by linarith [lameEig0_neg hk0 hk1]
    dsimp only [M_a]; positivity
  let M_tot : ℝ := 2 * M_a * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀‖ ^ 2 + 2 / γ₁
  have hMtot_pos : 0 < M_tot := by
    dsimp only [M_tot]
    exact add_pos_of_nonneg_of_pos (by positivity) (div_pos zero_lt_two hγ₁)
  let κ : ℝ := (-lameVakhitovD1 L k hk2) / (A * M_tot)
  refine ⟨κ, div_pos hgap (mul_pos hA_pos hMtot_pos), fun p hp_zm ↦ ?_⟩
  intro β
  let a : ℝ := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) / ‖PeriodicSobolev.toL2 f₀‖ ^ 2
  let p_perp : HPer L 2 := p - a • f₀ - β • f₁
  have hp_f0 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_perp)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
    have h10 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
      rw [l2Inner_def, real_inner_comm, ← l2Inner_def]; exact hf01_orth
    rw [show p_perp = p - a • f₀ - β • f₁ from rfl, l2Inner_toLower_sub, l2Inner_toLower_sub,
      l2Inner_toLower_smul, l2Inner_toLower_smul, l2Inner_toLower_self, h10]
    dsimp only [a]; rw [div_mul_cancel₀ _ hf0_norm.ne']; ring
  have hp_f1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_perp)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0 := by
    rw [show p_perp = p - a • f₀ - β • f₁ from rfl, l2Inner_toLower_sub, l2Inner_toLower_sub,
      l2Inner_toLower_smul, l2Inner_toLower_smul, l2Inner_toLower_self, hf01_orth]
    dsimp only [β]; rw [div_mul_cancel₀ _ hf1_norm.ne']; ring
  have hQ_p_ft : Q p ftilde = 0 := by
    rw [hQ_symm]
    dsimp only [Q]
    rw [lameOpL1_lameInverseOneHPer2 hk0 hk1, l2Inner_def, PeriodicSobolev.toL2_toLower]
    have hp_cos0 : torusCosCoeff p.val 0 = 0 := by
      rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hp_zm
    have hae := (ae_periodicBoxMeasure_iff hL.out).1 (coeFn_l2ConstOne L)
    rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      ← (hasSum_inner_periodicBoxMeasure hL.out (l2ConstOne L).val p.val).tsum_eq]
    have hcoeff1 (j : Fin 1 → ℤ) :
        torusCosCoeff (l2ConstOne L).val j = (if j = 0 then 1 else 0) ∧
        torusSinCoeff (l2ConstOne L).val j = 0 := by
      have hi : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-j) z) :=
        (mFourier (-j)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hre : (∫ z, (mFourier (-j) z).re • (1 : ℝ)) =
          Complex.reCLM (∫ z, mFourier (-j) z) :=
        (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans
          (Complex.reCLM.integral_comp_comm hi)
      have him : (∫ z, (mFourier (-j) z).im • (1 : ℝ)) =
          Complex.imCLM (∫ z, mFourier (-j) z) :=
        (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans
          (Complex.imCLM.integral_comp_comm hi)
      rw [torusCosCoeff_congr_ae hae j, torusCosCoeff_def, hre,
        torusSinCoeff_congr_ae hae j, torusSinCoeff_def, him,
        _root_.TauCeti.UnitAddTorus.integral_mFourier]
      by_cases hj : j = 0 <;> simp [hj]
    rw [tsum_eq_single (0 : Fin 1 → ℤ) fun j hj ↦ by
      simp [(hcoeff1 j).1, (hcoeff1 j).2, hj]]
    simp [(hcoeff1 0).1, (hcoeff1 0).2, hp_cos0]
  have hp_eq : p = a • f₀ + β • f₁ + p_perp := by simp [p_perp]
  have hft_eq : ftilde = α₀ • f₀ + β₀ • f₁ + ft_perp := by simp [ft_perp]
  have hQ_f0_f0 : Q f₀ f₀ = lameEig0 k * ‖PeriodicSobolev.toL2 f₀‖ ^ 2 := by
    dsimp only [Q]; simpa only [PeriodicSobolev.toL2_toLower] using
      (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.2.1
  have hQ_f0_p : Q f₀ p_perp = 0 := by
    rw [hQ_f0_left, l2Inner_def, real_inner_comm, ← l2Inner_def, hp_f0, mul_zero]
  have hQ_p_f0 : Q p_perp f₀ = 0 := by rw [hQ_symm, hQ_f0_p]
  have hQ_f0_ft : Q f₀ ft_perp = 0 := by
    rw [hQ_f0_left, l2Inner_def, real_inner_comm, ← l2Inner_def, hft_f0, mul_zero]
  have hQ_ft_f0 : Q ft_perp f₀ = 0 := by rw [hQ_symm, hQ_f0_ft]
  have hcross : a * α₀ * (lameEig0 k * ‖PeriodicSobolev.toL2 f₀‖ ^ 2) +
      Q p_perp ft_perp = 0 := by
    have h0 := hQ_p_ft
    conv_lhs at h0 => rw [hp_eq, hft_eq]
    simp only [hQ_add_left, hadd_r, hQ_smul_left, hsmul_r, hQ_f1_left, hQ_f1_right, hQ_f0_ft,
      hQ_p_f0, hQ_f0_f0] at h0
    linarith
  have hQp : Q p p = lameEig0 k * a ^ 2 * ‖PeriodicSobolev.toL2 f₀‖ ^ 2 + Q p_perp p_perp := by
    conv_lhs => rw [hp_eq]
    simp only [hQ_add_left, hadd_r, hQ_smul_left, hsmul_r, hQ_f1_left, hQ_f1_right, hQ_f0_p,
      hQ_p_f0, hQ_f0_f0]
    ring
  have hcs := hcs_Q p_perp ft_perp hp_f0 hp_f1 hft_f0 hft_f1
  have ha_sq_eq : (-lameEig0 k * a ^ 2 * ‖PeriodicSobolev.toL2 f₀‖ ^ 2) * A =
      (a * α₀ * (lameEig0 k * ‖PeriodicSobolev.toL2 f₀‖ ^ 2)) ^ 2 := by
    dsimp only [A]; ring
  have hprod_le : (-lameEig0 k * a ^ 2 * ‖PeriodicSobolev.toL2 f₀‖ ^ 2) * A ≤
      Q p_perp p_perp * B := by
    rw [ha_sq_eq, show a * α₀ * (lameEig0 k * ‖PeriodicSobolev.toL2 f₀‖ ^ 2) =
      -Q p_perp ft_perp by linarith, neg_sq]
    exact hcs
  have hA_mul : (-lameVakhitovD1 L k hk2) * Q p_perp p_perp ≤ A * Q p p := by
    have h1 : (-lameVakhitovD1 L k hk2) = A - B := by linarith
    rw [h1, hQp]; nlinarith
  have hQ_gap : ((-lameVakhitovD1 L k hk2) / A) * Q p_perp p_perp ≤ Q p p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA_pos]; linarith
  have ha_sq_bd : a ^ 2 ≤ M_a * Q p_perp p_perp := by
    have hden_pos : 0 < (-lameEig0 k) * ‖PeriodicSobolev.toL2 f₀‖ ^ 2 * A :=
      mul_pos (mul_pos (by linarith [lameEig0_neg hk0 hk1]) hf0_norm) hA_pos
    rw [show M_a * Q p_perp p_perp =
        (Q p_perp p_perp * B) / ((-lameEig0 k) * ‖PeriodicSobolev.toL2 f₀‖ ^ 2 * A) by
      dsimp only [M_a]; ring, le_div_iff₀ hden_pos]
    linarith
  have hpperp_bd : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_perp‖ ^ 2 ≤
      (1 / γ₁) * Q p_perp p_perp := by
    rw [one_div_mul_eq_div, le_div_iff₀ hγ₁, mul_comm]
    exact hcoer₁ p_perp hp_f0 hp_f1
  have hrem_bd : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (p - β • f₁)‖ ^ 2 ≤
      M_tot * Q p_perp p_perp := by
    have hsplit : p - β • f₁ = a • f₀ + p_perp := by dsimp only [p_perp]; abel
    rw [hsplit, map_add, map_smul]
    have h1 := norm_sq_add_le_two' (a • PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_perp)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hterm1 : 2 * (a ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀‖ ^ 2) ≤
        2 * M_a * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀‖ ^ 2 * Q p_perp p_perp := by
      calc 2 * (a ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀‖ ^ 2)
          ≤ 2 * (M_a * Q p_perp p_perp *
              ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀‖ ^ 2) := by gcongr
        _ = _ := by ring
    have hterm2 : 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_perp‖ ^ 2 ≤
        (2 / γ₁) * Q p_perp p_perp := by
      calc 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_perp‖ ^ 2
          ≤ 2 * ((1 / γ₁) * Q p_perp p_perp) := by gcongr
        _ = _ := by ring
    have h2 : 2 * (a ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₀‖ ^ 2) +
        2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_perp‖ ^ 2 ≤ M_tot * Q p_perp p_perp := by
      dsimp only [M_tot]; linarith
    exact h1.trans h2
  change κ * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (p - β • f₁)‖ ^ 2 ≤ Q p p
  calc κ * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (p - β • f₁)‖ ^ 2
      ≤ κ * (M_tot * Q p_perp p_perp) :=
        mul_le_mul_of_nonneg_left hrem_bd (div_nonneg hgap.le (mul_pos hA_pos hMtot_pos).le)
    _ = ((-lameVakhitovD1 L k hk2) / A) * Q p_perp p_perp := by
        dsimp only [κ]; field_simp [hA_pos.ne', hMtot_pos.ne']
    _ ≤ Q p p := hQ_gap

/-- Nonnegativity and remainder coercivity of $\mathcal{L}_\Pi$ on
$H^2_{\mathrm{per}, m}([0, L]) \times H^1_{\mathrm{per}, m}([0, L])$ (Section 3.2 Proposition
`\ref{leman1}`). -/
theorem lameOpLPi_nonneg {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    let h := snoidalWaveCMap L k (by nlinarith)
    let f₁ := lameFun1HPer2 L k (by nlinarith)
    (∀ pq : HPerM L 2 × HPerM L 1,
      0 ≤ l2Inner L (lameOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (lameOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) ∧
    (∃ κ₀ > 0, ∀ pq : HPerM L 2 × HPerM L 1,
      let β := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
      κ₀ * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (pq.1.1 - β • f₁)‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖ ^ 2) ≤
        l2Inner L (lameOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (lameOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  obtain ⟨κ, hκ, hcoer⟩ := l2Inner_lameOpL1_coercive_on_zeroMean (L := L) hk0 hk1
  refine ⟨fun pq ↦ ?_, ⟨min κ 1, lt_min hκ zero_lt_one, fun pq ↦ ?_⟩⟩
  · rw [l2Inner_lameOpLPi_eq_lameOpL, l2Inner_lameOpL_eq_lameOpL1_add_norm_sq, ← hω]
    have hp_zm : IsPeriodicZeroMean (PeriodicSobolev.toL2 pq.1.1) :=
      (mem_periodicZeroMeanSubspace_iff pq.1.1).1 pq.1.2
    have h1 := hcoer pq.1.1 hp_zm
    have h1_nn : 0 ≤ l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) pq.1.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) :=
      (mul_nonneg hκ.le (sq_nonneg _)).trans h1
    exact add_nonneg h1_nn (sq_nonneg _)
  · intro β
    rw [l2Inner_lameOpLPi_eq_lameOpL, l2Inner_lameOpL_eq_lameOpL1_add_norm_sq, ← hω]
    have hp_zm : IsPeriodicZeroMean (PeriodicSobolev.toL2 pq.1.1) :=
      (mem_periodicZeroMeanSubspace_iff pq.1.1).1 pq.1.2
    have h1 := hcoer pq.1.1 hp_zm
    have hm1 : min κ 1 ≤ κ := min_le_left _ _
    have hm2 : min κ 1 ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (pq.1.1 - β • lameFun1HPer2 L k hk2)‖,
      sq_nonneg ‖PeriodicSobolev.toL2 pq.2.1 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖]

/-- Simple zero eigenvalue $\ker(\mathcal{L}_\Pi) = \mathrm{span}\{(h', c h'')\}$ in
$H^2_{\mathrm{per}, m}([0, L]) \times H^1_{\mathrm{per}, m}([0, L])$ (`\label{leman1}`). -/
theorem ker_lameOpLPi_eq_span {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) (pq : HPerM L 2 × HPerM L 1) :
    lameOpLPi L c (snoidalWaveCMap L k (by nlinarith)) pq = (0, 0) ↔
      ∃ α : ℝ, pq = α • (lameFun1HPer2M L k hk0 hk1,
        c • lameFun1DerivHPer1M L k (by nlinarith)) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set f₁ := lameFun1HPer2 L k hk2
  set f₁' := lameFun1DerivHPer1 L k hk2
  set f₁M := lameFun1HPer2M L k hk0 hk1
  set f₁'M := lameFun1DerivHPer1M L k hk2
  refine ⟨fun hpq ↦ ?_, ?_⟩
  · obtain ⟨κ₀, hκ₀, hcoer⟩ := (lameOpLPi_nonneg (L := L) hk0 hk1 hω).2
    have hinner0 : l2Inner L (lameOpLPi L c (snoidalWaveCMap L k hk2) pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (lameOpLPi L c (snoidalWaveCMap L k hk2) pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) = 0 := by
      rw [hpq]; simp [l2Inner_def]
    set β := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
    have hle := hcoer pq
    rw [hinner0] at hle
    have hsum_le : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (pq.1.1 - β • f₁)‖ ^ 2 +
        ‖PeriodicSobolev.toL2 pq.2.1 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖ ^ 2 ≤ 0 := by
      by_contra hpos; push Not at hpos; linarith [mul_pos hκ₀ hpos]
    have hrem0 : PeriodicSobolev.toLower (by omega : 1 ≤ 2) (pq.1.1 - β • f₁) = 0 := by
      have hsq0 : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (pq.1.1 - β • f₁)‖ ^ 2 ≤ 0 := by
        linarith [sq_nonneg
          ‖PeriodicSobolev.toL2 pq.2.1 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
    have hp_raw : pq.1.1 = β • f₁ :=
      sub_eq_zero.1 (PeriodicSobolev.toLower_injective (by omega : 1 ≤ 2)
        (by rw [hrem0, map_zero]))
    have hq_L2 : PeriodicSobolev.toL2 pq.2.1 =
        PeriodicSobolev.toL2 (c • dxCLM L 1 pq.1.1) := by
      rw [map_smul]
      have hsq0 : ‖PeriodicSobolev.toL2 pq.2.1 -
          c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖ ^ 2 ≤ 0 := by
        linarith [sq_nonneg ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (pq.1.1 - β • f₁)‖]
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
    have hq_raw : pq.2.1 = β • (c • f₁') := by
      have h1 : pq.2.1 = c • dxCLM L 1 pq.1.1 := by
        apply PeriodicSobolev.ext
        simpa only [PeriodicSobolev.toL2_apply] using hq_L2
      rw [h1, hp_raw, map_smul, smul_comm c β, ← lameFun1DerivHPer1_def]
    have h1m : pq.1 = β • f₁M :=
      Subtype.ext (by simpa only [f₁M, Submodule.coe_smul, coe_lameFun1HPer2M] using hp_raw)
    have h2m : pq.2 = β • (c • f₁'M) :=
      Subtype.ext (by simpa only [f₁'M, Submodule.coe_smul, coe_lameFun1DerivHPer1M] using hq_raw)
    exact ⟨β, Prod.ext h1m h2m⟩
  · rintro ⟨α, rfl⟩
    have hkerL : lameOpL L c (snoidalWaveCMap L k hk2) (α • f₁, α • (c • f₁')) = (0, 0) :=
      (ker_lameOpL_eq_span hk0 hk1 hω _).2 ⟨α, rfl⟩
    have hfst : (α • f₁M).1 = α • f₁ := by
      dsimp only [f₁M]; rw [Submodule.coe_smul, coe_lameFun1HPer2M]
    have hsnd : (α • (c • f₁'M)).1 = α • (c • f₁') := by
      dsimp only [f₁'M]; simp only [Submodule.coe_smul, coe_lameFun1DerivHPer1M]; rfl
    ext1 <;> apply Subtype.ext
    · have h1 : (lameOpL L c (snoidalWaveCMap L k hk2) (α • f₁, α • (c • f₁'))).1 = 0 :=
        congrArg Prod.fst hkerL
      simp only [lameOpLPi_apply, Prod.smul_fst, Prod.smul_snd, hfst, hsnd, h1, map_zero,
        Submodule.coe_zero]
    · have h2 : (lameOpL L c (snoidalWaveCMap L k hk2) (α • f₁, α • (c • f₁'))).2 = 0 :=
        congrArg Prod.snd hkerL
      simp only [lameOpLPi_apply, Prod.smul_fst, Prod.smul_snd, hfst, hsnd, h2, Submodule.coe_zero]

/-- Strict $H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ coercivity of $\mathcal{L}_\Pi$ on
$\{(h', c h'')\}^\perp$ (`\label{leman1}`). -/
theorem l2Inner_lameOpLPi_coercive {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    let h := snoidalWaveCMap L k (by nlinarith)
    let f₁ := lameFun1HPer2 L k (by nlinarith)
    let f₁' := lameFun1DerivHPer1 L k (by nlinarith)
    ∃ C > 0, ∀ pq : HPerM L 2 × HPerM L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • f₁')) = 0 →
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (lameOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (lameOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set f₁ := lameFun1HPer2 L k hk2
  have hf1_pos : 0 < ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    simpa only [PeriodicSobolev.toL2_toLower] using (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
  obtain ⟨κ₀, hκ₀, hcoer⟩ := (lameOpLPi_nonneg (L := L) hk0 hk1 hω).2
  obtain ⟨C_n, hC_n, hnorm_le⟩ := norm_sq_le_of_orth_f1' (L := L) hk0 hk1 c
  refine ⟨κ₀ / C_n, div_pos hκ₀ hC_n, fun pq horth ↦ ?_⟩
  set β := l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) / ‖PeriodicSobolev.toL2 f₁‖ ^ 2
  set p_rem := pq.1.1 - β • f₁
  have hp_split : pq.1.1 = β • f₁ + p_rem := by simp [p_rem]
  have hrem_f1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_rem)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = 0 := by
    rw [show p_rem = pq.1.1 - β • f₁ from rfl, l2Inner_toLower_sub, l2Inner_toLower_smul,
      l2Inner_toLower_self]
    dsimp only [β]; rw [div_mul_cancel₀ _ hf1_pos.ne', sub_self]
  have hn := hnorm_le pq.1.1 p_rem pq.2.1 β hp_split hrem_f1 horth
  have hco := hcoer pq
  calc (κ₀ / C_n) * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2)
      ≤ (κ₀ / C_n) * (C_n * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hn (div_nonneg hκ₀.le hC_n.le)
    _ = κ₀ * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1 - c • PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1)‖ ^ 2) := by
        field_simp [hC_n.ne']
    _ ≤ _ := hco

/-- Strict $\mathbb{L}^2_{\mathrm{per}}$ coercivity of $\mathcal{L}_\Pi$ on
$\{(h', c h'')\}^\perp$ (`\eqref{positiveL12}`, Section 3.2 Proposition `\ref{leman1}`). -/
theorem l2Inner_lameOpLPi_l2_coercive {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    let h := snoidalWaveCMap L k (by nlinarith)
    let f₁ := lameFun1HPer2 L k (by nlinarith)
    let f₁' := lameFun1DerivHPer1 L k (by nlinarith)
    ∃ C > 0, ∀ pq : HPerM L 2 × HPerM L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • f₁')) = 0 →
      C * (‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (lameOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (lameOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) := by
  obtain ⟨C, hC, hco⟩ := l2Inner_lameOpLPi_coercive (L := L) hk0 hk1 hω
  refine ⟨C, hC, fun pq horth ↦ ?_⟩
  have hp_le : ‖PeriodicSobolev.toL2 pq.1.1‖ ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ := by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) pq.1.1]
    exact PeriodicSobolev.norm_toL2_le _
  have hsq : ‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hp_le
  have hsum : ‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2 ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ ^ 2 +
        ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2 := by linarith [hsq]
  exact (mul_le_mul_of_nonneg_left hsum hC.le).trans (hco pq horth)

/-- **Section 3.2 Proposition `\ref{leman1}` (lines 678–782)**: for $L > 0$, $k \in (0, 1)$, and
speed $c$ with $1 - c^2 = \mathrm{snoidalOmega}\ L\ k$, the constrained operator $\mathcal{L}_\Pi$
(equivalently `constrainedOpLPi`) on
$H^2_{\mathrm{per}, m}([0, L]) \times H^1_{\mathrm{per}, m}([0, L])$:
1. is positive semidefinite ($\mathrm{n}(\mathcal{L}_\Pi) = 0$);
2. has simple zero eigenvalue $\ker(\mathcal{L}_\Pi) = \mathrm{span}\{(h', c h'')\}$
   ($\mathrm{z}(\mathcal{L}_\Pi) = 1$);
3. is strictly coercive in both $H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ and
   $\mathbb{L}^2_{\mathrm{per}, m}$ on $\{(h', c h'')\}^\perp$ (`\eqref{positiveL12}`). -/
theorem prop_leman1 {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalOmega L k = 1 - c ^ 2) :
    let h := snoidalWaveCont L k ⟨hk0, hk1⟩
    let h' := dxCLM L 2 (snoidalWaveHPer L k ⟨hk0, hk1⟩ 3).1
    let h'' := dxCLM L 1 h'
    (∀ pq : HPerM L 2 × HPerM L 1,
      0 ≤ l2Inner L (constrainedOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (constrainedOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) ∧
    (∀ pq : HPerM L 2 × HPerM L 1,
      constrainedOpLPi L c h pq = (0, 0) ↔
        ∃ α : ℝ, pq.1.1 = α • h' ∧ pq.2.1 = α • (c • h'')) ∧
    (∃ C > 0, ∀ pq : HPerM L 2 × HPerM L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')) = 0 →
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (constrainedOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (constrainedOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) ∧
    (∃ C₂ > 0, ∀ pq : HPerM L 2 × HPerM L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')) = 0 →
      C₂ * (‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (constrainedOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (constrainedOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) := by
  have hcm := snoidalWaveCont_eq_snoidalWaveCMap L k ⟨hk0, hk1⟩
  have hh' := dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 (L := L) ⟨hk0, hk1⟩
  have hh'' := dxCLM_dxCLM_snoidalWaveHPer_eq_lameFun1DerivHPer1 (L := L) ⟨hk0, hk1⟩
  have hnn := (lameOpLPi_nonneg (L := L) hk0 hk1 hω).1
  have hker := fun pq ↦ ker_lameOpLPi_eq_span (L := L) hk0 hk1 hω pq
  have hco1 := l2Inner_lameOpLPi_coercive (L := L) hk0 hk1 hω
  have hco2 := l2Inner_lameOpLPi_l2_coercive (L := L) hk0 hk1 hω
  refine ⟨fun pq ↦ ?_, fun pq ↦ ?_, ?_, ?_⟩
  · simpa only [constrainedOpLPi_eq_lameOpLPi, hcm] using hnn pq
  · rw [constrainedOpLPi_eq_lameOpLPi, hcm, hker]
    refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, ?_, ?_⟩, fun ⟨α, h1, h2⟩ ↦ ⟨α, ?_⟩⟩
    · simpa only [Prod.smul_fst, Submodule.coe_smul, hh', coe_lameFun1HPer2M] using
        congrArg (fun x ↦ x.1.1) hα
    · simpa only [Prod.smul_snd, Submodule.coe_smul, hh'', coe_lameFun1DerivHPer1M] using
        congrArg (fun x ↦ x.2.1) hα
    · ext1 <;> apply Subtype.ext
      · simpa only [Prod.smul_fst, Submodule.coe_smul, hh', coe_lameFun1HPer2M] using h1
      · simpa only [Prod.smul_snd, Submodule.coe_smul, hh'', coe_lameFun1DerivHPer1M] using h2
  · obtain ⟨C, hC, hc⟩ := hco1
    refine ⟨C, hC, fun pq horth ↦ ?_⟩
    rw [constrainedOpLPi_eq_lameOpLPi, hcm]
    apply hc pq
    simpa only [hh', hh'', lameFun1DerivHPer1_def] using horth
  · obtain ⟨C₂, hC₂, hc₂⟩ := hco2
    refine ⟨C₂, hC₂, fun pq horth ↦ ?_⟩
    rw [constrainedOpLPi_eq_lameOpLPi, hcm]
    apply hc₂ pq
    simpa only [hh', hh'', lameFun1DerivHPer1_def] using horth

end Papers.arxiv_2506_05547
