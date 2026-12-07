module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_14436.OscillationSpace
public import Papers.arxiv_2508_14436.Perturbation

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Barnsley–Navascués Fractal Operators on Oscillation Spaces

This module formalizes the $\alpha$-fractal function $f^\alpha_{N,b} \in \mathcal{C}^\beta(SG)$,
the bounded linear Barnsley–Navascués fractal operator
$\mathcal{F}^\alpha_{N,T} : \mathcal{C}^\beta(SG) \to \mathcal{C}^\beta(SG)$, and all eight
operator-theoretic properties in Theorem 3.2 of Asheesh Kumar Yadav, Himanshu Kumar, Saurabh Verma,
and Bilel Selmi, *Barnsley-Navascués fractal operators on Banach spaces on the Sierpiński gasket*
(`arXiv:2508.14436v2`).

## Main declarations

- **Scaling norms and $\mathcal{C}^\beta(SG)$ $\alpha$-fractal functions**:
  `Papers.arxiv_2508_14436.sgOscSupNorm`, `Papers.arxiv_2508_14436.sgOscMaxNorm`,
  `Papers.arxiv_2508_14436.sgAlphaFractal_mem_oscillationSpace`,
  `Papers.arxiv_2508_14436.oscAlphaFractal`,
  `Papers.arxiv_2508_14436.norm_oscAlphaFractal_sub_le_mul`,
  `Papers.arxiv_2508_14436.norm_oscAlphaFractal_sub_le`.
- **Fractal operator $\mathcal{F}^\alpha_{N,T}$ and Theorem 3.2 (items 1–8)**:
  `Papers.arxiv_2508_14436.oscFractalOp`,
  `Papers.arxiv_2508_14436.oscFractalOp_sub_norm_le`,
  `Papers.arxiv_2508_14436.oscFractalOp_eq_id_of_sgOscMaxNorm_eq_zero`,
  `Papers.arxiv_2508_14436.oscFractalOp_eq_id_of_eq_id`,
  `Papers.arxiv_2508_14436.opNorm_oscFractalOp_le`,
  `Papers.arxiv_2508_14436.antilipschitz_and_injective_oscFractalOp`,
  `Papers.arxiv_2508_14436.oscFractalOpEquiv`,
  `Papers.arxiv_2508_14436.le_opNorm_oscFractalOpEquiv_symm`,
  `Papers.arxiv_2508_14436.opNorm_oscFractalOpEquiv_symm_le`,
  `Papers.arxiv_2508_14436.oscFractalOp_fixedPoint_of_fixedPoint`,
  `Papers.arxiv_2508_14436.fixedPoint_of_oscFractalOp_fixedPoint`,
  `Papers.arxiv_2508_14436.one_le_opNorm_oscFractalOp_of_fixedPoint`,
  `Papers.arxiv_2508_14436.not_isCompactOperator_oscFractalOp`,
  `Papers.arxiv_2508_14436.isFredholm_and_index_eq_zero_oscFractalOp`,
  `Papers.arxiv_2508_14436.theorem_3_2`,
  `Papers.arxiv_2508_14436.isCompactOperator_oscFractalOp_log_three_div_log_two`,
  `Papers.arxiv_2508_14436.exists_isCompactOperator_oscFractalOp_counterexample`,
  `Papers.arxiv_2508_14436.not_theorem_3_2_item7_unrestricted`,
  `Papers.arxiv_2508_14436.oscVertexInterpOp1`,
  `Papers.arxiv_2508_14436.exists_opNorm_oscFractalOpEquiv_symm_gt_unscaled`,
  `Papers.arxiv_2508_14436.not_theorem_3_2_item4_unscaled_bound`,
  `Papers.arxiv_2508_14436.theorem_3_2_item4_bound_comparison`.

## Source correspondence

- Bounded linear fractal operator $\mathcal{F}^\alpha_{N,T}$ and Theorem 3.2 (`\label{thm32}`,
  items 1–8) (`main2.tex`, Section 3.1, lines 250–419,
  `arXiv:2508.14436v2`): `sgOscSupNorm`, `sgOscMaxNorm`, `oscAlphaFractal`, `oscFractalOp`,
  `oscFractalOp_sub_norm_le`, `opNorm_oscFractalOp_le`, `antilipschitz_and_injective_oscFractalOp`,
  `oscFractalOpEquiv`, `le_opNorm_oscFractalOpEquiv_symm`, `opNorm_oscFractalOpEquiv_symm_le`,
  `oscFractalOp_fixedPoint_of_fixedPoint`, `fixedPoint_of_oscFractalOp_fixedPoint`,
  `one_le_opNorm_oscFractalOp_of_fixedPoint`, `not_isCompactOperator_oscFractalOp`,
  `isFredholm_and_index_eq_zero_oscFractalOp`, `theorem_3_2`,
  `isCompactOperator_oscFractalOp_log_three_div_log_two`,
  `exists_isCompactOperator_oscFractalOp_counterexample`,
  `not_theorem_3_2_item7_unrestricted`, `oscVertexInterpOp1`,
  `exists_opNorm_oscFractalOpEquiv_symm_gt_unscaled`,
  `not_theorem_3_2_item4_unscaled_bound`, `theorem_3_2_item4_bound_comparison`.

## Formalization Notes

See `README.md#formalization-notes`:
1. Theorem 3.2(4) (`main2.tex:286` vs. `main2.tex:386`): missing $2^{N\beta}$ scaling factor in the
   displayed inverse operator-norm bounds (`exists_opNorm_oscFractalOpEquiv_symm_gt_unscaled`,
   `not_theorem_3_2_item4_unscaled_bound`).
2. Theorem 3.2(7) (`main2.tex:198,290,413`): at the upper endpoint $\beta = \log 3 / \log 2$,
   $\mathcal{C}^{\log 3 / \log 2}(SG)$ is $1$-dimensional, so $\mathcal{F}^\alpha_{N,T}$ is compact
   (`isCompactOperator_oscFractalOp_log_three_div_log_two`,
   `exists_isCompactOperator_oscFractalOp_counterexample`, `not_theorem_3_2_item7_unrestricted`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open ContinuousLinearMap

section OscillationFractalOperator

/-- Maximum uniform norm $\|\alpha\|_\infty = \max_{w \in (\mathrm{Fin}\,3)^N} \|\alpha_w\|_\infty$
of a scaling family $\alpha : (\mathrm{Fin}\,3)^N \to \mathcal{C}^\beta(SG)$. -/
noncomputable def sgOscSupNorm {N : ℕ} {β : ℝ}
    (α : (Fin N → Fin 3) → OscillationSpace β) : ℝ :=
  sgSupNorm (fun w ↦ (α w).toContinuousMap)

theorem sgOscSupNorm_nonneg {N : ℕ} {β : ℝ} (α : (Fin N → Fin 3) → OscillationSpace β) :
    0 ≤ sgOscSupNorm α := sgSupNorm_nonneg _

/-- Maximum oscillation-space norm
$\|\alpha\|_{\mathcal{C}^\beta} = \max_{w \in (\mathrm{Fin}\,3)^N} \|\alpha_w\|_{\mathcal{C}^\beta}$
of a scaling family $\alpha : (\mathrm{Fin}\,3)^N \to \mathcal{C}^\beta(SG)$. -/
noncomputable def sgOscMaxNorm {N : ℕ} (β : ℝ)
    (α : (Fin N → Fin 3) → OscillationSpace β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ‖α w‖)

theorem norm_le_sgOscMaxNorm {N : ℕ} (β : ℝ) (α : (Fin N → Fin 3) → OscillationSpace β)
    (w : Fin N → Fin 3) : ‖α w‖ ≤ sgOscMaxNorm β α :=
  Finset.le_sup' (fun u ↦ ‖α u‖) (Finset.mem_univ w)

theorem sgOscMaxNorm_nonneg {N : ℕ} (β : ℝ) (α : (Fin N → Fin 3) → OscillationSpace β) :
    0 ≤ sgOscMaxNorm β α :=
  (norm_nonneg (α (fun _ ↦ 0))).trans (norm_le_sgOscMaxNorm β α (fun _ ↦ 0))

theorem sgOscSeminorm_le_sgOscMaxNorm {N : ℕ} (β : ℝ)
    (α : (Fin N → Fin 3) → OscillationSpace β) (w : Fin N → Fin 3) :
    sgOscSeminorm (α w) ≤ sgOscMaxNorm β α :=
  (sgOscSeminorm_le_norm (α w)).trans (norm_le_sgOscMaxNorm β α w)

theorem sgOscSupNorm_le_sgOscMaxNorm {N : ℕ} (β : ℝ)
    (α : (Fin N → Fin 3) → OscillationSpace β) :
    sgOscSupNorm α ≤ sgOscMaxNorm β α := by
  rw [sgOscSupNorm, sgSupNorm_def]
  exact (Finset.sup'_le_iff _ _).mpr fun w _ ↦
    (norm_toContinuousMap_le (α w)).trans (norm_le_sgOscMaxNorm β α w)

@[simp, grind =] theorem sgOscMaxNorm_eq_zero_iff {N : ℕ} (β : ℝ)
    (α : (Fin N → Fin 3) → OscillationSpace β) :
    sgOscMaxNorm β α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ funext fun w ↦ ?_, fun h ↦ ?_⟩
  · exact norm_eq_zero.mp (le_antisymm ((norm_le_sgOscMaxNorm β α w).trans_eq h) (norm_nonneg _))
  · subst h
    refine le_antisymm ?_ (sgOscMaxNorm_nonneg β 0)
    rw [sgOscMaxNorm, Finset.sup'_le_iff]
    intro w _; change ‖(0 : OscillationSpace β)‖ ≤ 0; simp

/-- If $2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta}) < 1$ with $\beta > 0$, then
$\|\alpha\|_\infty < 1$. -/
theorem sgSupNorm_lt_one_of_osc_bound {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    {α : (Fin N → Fin 3) → OscillationSpace β}
    (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1) :
    sgSupNorm (fun w ↦ (α w).toContinuousMap) < 1 := by
  have hpow : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * β) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hβ₀.le)
  have hsum_nonneg : 0 ≤ sgOscSupNorm α + sgOscMaxNorm β α :=
    add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α)
  calc sgSupNorm (fun w ↦ (α w).toContinuousMap)
      = sgOscSupNorm α := rfl
    _ ≤ sgOscSupNorm α + sgOscMaxNorm β α := le_add_of_nonneg_right (sgOscMaxNorm_nonneg β α)
    _ ≤ (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) :=
        le_mul_of_one_le_left hsum_nonneg hpow
    _ < 1 := hα

private lemma sgTotalOsc_alphaFractal_sub_level_le {N m : ℕ} {β : ℝ}
    {α : (Fin N → Fin 3) → OscillationSpace β}
    (hα_sup : sgSupNorm (fun w ↦ (α w).toContinuousMap) < 1)
    (f b : OscillationSpace β)
    (hfb : ∀ i : Fin 3, b.toContinuousMap (sgVertexPt i) = f.toContinuousMap (sgVertexPt i)) :
    let g := sgAlphaFractal (fun w ↦ (α w).toContinuousMap) hα_sup f.toContinuousMap
      b.toContinuousMap hfb
    sgTotalOsc (N + m) (g - f.toContinuousMap) / sgOscWeight β (N + m) ≤
      (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α *
        (sgTotalOsc m (g - b.toContinuousMap) / sgOscWeight β m) +
      (2 : ℝ) ^ ((N : ℝ) * β) * sgOscMaxNorm β α * ‖g - b.toContinuousMap‖ := by
  intro g
  rw [sgTotalOsc_add N m (g - f.toContinuousMap), sgOscWeight_add β N m]
  have hbranch : ∀ w : Fin N → Fin 3,
      sgTotalOsc m ((g - f.toContinuousMap).comp (sgSubMap w)) ≤
        sgOscSupNorm α * sgTotalOsc m (g - b.toContinuousMap) +
          ‖g - b.toContinuousMap‖ * sgTotalOsc m (α w).toContinuousMap := by
    intro w
    have hcomp : (g - f.toContinuousMap).comp (sgSubMap w) =
        (α w).toContinuousMap * (g - b.toContinuousMap) := by
      ext u; simp only [ContinuousMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
        g, sgAlphaFractal_sgSubMap]; ring
    rw [hcomp, sgTotalOsc_def, sgTotalOsc_def, sgTotalOsc_def]
    have hα_le : ‖(α w).toContinuousMap‖ ≤ sgOscSupNorm α :=
      norm_le_sgSupNorm (fun v ↦ (α v).toContinuousMap) w
    calc ∑ τ : Fin m → Fin 3, sgCellOsc ((α w).toContinuousMap * (g - b.toContinuousMap)) τ
        ≤ ∑ τ : Fin m → Fin 3,
            (‖(α w).toContinuousMap‖ * sgCellOsc (g - b.toContinuousMap) τ +
              ‖g - b.toContinuousMap‖ * sgCellOsc (α w).toContinuousMap τ) :=
          Finset.sum_le_sum fun τ _ ↦ sgCellOsc_mul_le _ _ τ
      _ = ‖(α w).toContinuousMap‖ * ∑ τ : Fin m → Fin 3, sgCellOsc (g - b.toContinuousMap) τ +
            ‖g - b.toContinuousMap‖ * ∑ τ : Fin m → Fin 3, sgCellOsc (α w).toContinuousMap τ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ sgOscSupNorm α * ∑ τ : Fin m → Fin 3, sgCellOsc (g - b.toContinuousMap) τ +
            ‖g - b.toContinuousMap‖ * ∑ τ : Fin m → Fin 3, sgCellOsc (α w).toContinuousMap τ :=
          add_le_add
            (mul_le_mul_of_nonneg_right hα_le (Finset.sum_nonneg fun τ _ ↦ sgCellOsc_nonneg _ τ))
            le_rfl
  have hsum : ∑ w : Fin N → Fin 3,
      sgTotalOsc m ((g - f.toContinuousMap).comp (sgSubMap w)) ≤
      (3 : ℝ) ^ N * (sgOscSupNorm α * sgTotalOsc m (g - b.toContinuousMap) +
        ‖g - b.toContinuousMap‖ * (sgOscMaxNorm β α * sgOscWeight β m)) := by
    calc ∑ w : Fin N → Fin 3, sgTotalOsc m ((g - f.toContinuousMap).comp (sgSubMap w))
        ≤ ∑ _w : Fin N → Fin 3,
            (sgOscSupNorm α * sgTotalOsc m (g - b.toContinuousMap) +
              ‖g - b.toContinuousMap‖ * (sgOscMaxNorm β α * sgOscWeight β m)) := by
          refine Finset.sum_le_sum fun w _ ↦ (hbranch w).trans ?_
          gcongr
          rw [← div_le_iff₀ (sgOscWeight_pos β m)]
          exact (div_sgOscWeight_le_sgOscSeminorm (α w) m).trans
            (sgOscSeminorm_le_sgOscMaxNorm β α w)
      _ = (3 : ℝ) ^ N * (sgOscSupNorm α * sgTotalOsc m (g - b.toContinuousMap) +
            ‖g - b.toContinuousMap‖ * (sgOscMaxNorm β α * sgOscWeight β m)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hwN : 0 < sgOscWeight β N := sgOscWeight_pos β N
  have hwm : 0 < sgOscWeight β m := sgOscWeight_pos β m
  calc (∑ w : Fin N → Fin 3, sgTotalOsc m ((g - f.toContinuousMap).comp (sgSubMap w))) /
        (sgOscWeight β N * sgOscWeight β m)
      ≤ ((3 : ℝ) ^ N * (sgOscSupNorm α * sgTotalOsc m (g - b.toContinuousMap) +
          ‖g - b.toContinuousMap‖ * (sgOscMaxNorm β α * sgOscWeight β m))) /
          (sgOscWeight β N * sgOscWeight β m) :=
        div_le_div_of_nonneg_right hsum (mul_nonneg hwN.le hwm.le)
    _ = ((3 : ℝ) ^ N / sgOscWeight β N) * sgOscSupNorm α *
          (sgTotalOsc m (g - b.toContinuousMap) / sgOscWeight β m) +
        ((3 : ℝ) ^ N / sgOscWeight β N) * sgOscMaxNorm β α * ‖g - b.toContinuousMap‖ := by
        field_simp [hwN.ne', hwm.ne']
    _ = (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α *
          (sgTotalOsc m (g - b.toContinuousMap) / sgOscWeight β m) +
        (2 : ℝ) ^ ((N : ℝ) * β) * sgOscMaxNorm β α * ‖g - b.toContinuousMap‖ := by
        rw [three_pow_div_sgOscWeight]

/-- For $f, b \in \mathcal{C}^\beta(SG)$ agreeing on $V_0$ and scaling functions $\alpha$ with
$2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta}) < 1$, the $\alpha$-fractal
function $f^\alpha_{N,b}$ belongs to $\mathcal{C}^\beta(SG)$. -/
theorem sgAlphaFractal_mem_oscillationSpace {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    {α : (Fin N → Fin 3) → OscillationSpace β}
    (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
    (f b : OscillationSpace β)
    (hfb : ∀ i : Fin 3, b.toContinuousMap (sgVertexPt i) = f.toContinuousMap (sgVertexPt i)) :
    BddAbove (Set.range fun n : ℕ ↦
      sgTotalOsc n (sgAlphaFractal (fun w ↦ (α w).toContinuousMap)
        (sgSupNorm_lt_one_of_osc_bound hβ₀ hα) f.toContinuousMap b.toContinuousMap hfb) /
        sgOscWeight β n) := by
  let hα_sup := sgSupNorm_lt_one_of_osc_bound hβ₀ hα
  let g := sgAlphaFractal (fun w ↦ (α w).toContinuousMap) hα_sup f.toContinuousMap
    b.toContinuousMap hfb
  let r : ℝ := (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α
  have hr₀ : 0 ≤ r := mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (sgOscSupNorm_nonneg α)
  have hr₁ : r < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sgOscMaxNorm_nonneg β α))
      (by positivity)).trans_lt hα
  let A : ℝ := sgOscSeminorm f + r * sgOscSeminorm b +
    (2 : ℝ) ^ ((N : ℝ) * β) * sgOscMaxNorm β α * ‖g - b.toContinuousMap‖
  let B : ℝ := max (2 * (2 : ℝ) ^ ((N : ℝ) * β) * ‖g‖) (A / (1 - r))
  have hstep_gen : ∀ m : ℕ,
      sgTotalOsc (N + m) g / sgOscWeight β (N + m) ≤
        A + r * (sgTotalOsc m g / sgOscWeight β m) := by
    intro m
    have hrec := sgTotalOsc_alphaFractal_sub_level_le (m := m) hα_sup f b hfb
    have h1 : sgTotalOsc (N + m) g ≤
        sgTotalOsc (N + m) f.toContinuousMap + sgTotalOsc (N + m) (g - f.toContinuousMap) := by
      have heq : g = f.toContinuousMap + (g - f.toContinuousMap) := by abel
      conv_lhs => rw [heq]
      exact sgTotalOsc_add_le (N + m) _ _
    have h2 : sgTotalOsc m (g - b.toContinuousMap) ≤
        sgTotalOsc m g + sgTotalOsc m b.toContinuousMap := by
      have h2a := sgTotalOsc_add_le m g (-b.toContinuousMap)
      rw [sgTotalOsc_neg] at h2a; simpa only [sub_eq_add_neg] using h2a
    have hd1 : sgTotalOsc (N + m) g / sgOscWeight β (N + m) ≤
        sgTotalOsc (N + m) f.toContinuousMap / sgOscWeight β (N + m) +
          sgTotalOsc (N + m) (g - f.toContinuousMap) / sgOscWeight β (N + m) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h1 (sgOscWeight_pos β _).le
    have hd2 : sgTotalOsc m (g - b.toContinuousMap) / sgOscWeight β m ≤
        sgTotalOsc m g / sgOscWeight β m + sgTotalOsc m b.toContinuousMap / sgOscWeight β m := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h2 (sgOscWeight_pos β m).le
    have hf_le := div_sgOscWeight_le_sgOscSeminorm f (N + m)
    have hb_le := div_sgOscWeight_le_sgOscSeminorm b m
    dsimp only [A, r] at hrec ⊢; nlinarith
  have hAB : A + r * B ≤ B := by
    have hB_ge : A / (1 - r) ≤ B := le_max_right _ _
    rw [div_le_iff₀ (sub_pos.mpr hr₁)] at hB_ge; linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨A / (1 - r), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hs := hstep_gen n; simp only [zero_add] at hs
    have hr_eq : r = sgOscSupNorm α := by simp [r]
    rw [le_div_iff₀ (sub_pos.mpr hr₁), hr_eq]; rw [hr_eq] at hs; linarith
  · refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ N
      · calc sgTotalOsc n g / sgOscWeight β n
            ≤ (2 * (3 : ℝ) ^ n * ‖g‖) / sgOscWeight β n :=
              div_le_div_of_nonneg_right
                (sgTotalOsc_le_two_mul_three_pow_mul_norm n g) (sgOscWeight_pos β n).le
          _ = 2 * ((3 : ℝ) ^ n / sgOscWeight β n) * ‖g‖ := by ring
          _ = 2 * (2 : ℝ) ^ ((n : ℝ) * β) * ‖g‖ := by rw [three_pow_div_sgOscWeight]
          _ ≤ 2 * (2 : ℝ) ^ ((N : ℝ) * β) * ‖g‖ := by gcongr; norm_num
          _ ≤ B := le_max_left _ _
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = N + m := ⟨n - N, by omega⟩
        have hs := hstep_gen m; have ihm := ih m (by omega); nlinarith

/-- The $\alpha$-fractal function $f^\alpha_{N,b}$ viewed as an element of
$\mathcal{C}^\beta(SG)$. -/
noncomputable def oscAlphaFractal {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (α : (Fin N → Fin 3) → OscillationSpace β)
    (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
    (f b : OscillationSpace β)
    (hfb : ∀ i : Fin 3, b.toContinuousMap (sgVertexPt i) = f.toContinuousMap (sgVertexPt i)) :
    OscillationSpace β :=
  ⟨sgAlphaFractal (fun w ↦ (α w).toContinuousMap) (sgSupNorm_lt_one_of_osc_bound hβ₀ hα)
    f.toContinuousMap b.toContinuousMap hfb,
    sgAlphaFractal_mem_oscillationSpace hβ₀ hα f b hfb⟩

@[simp, grind =] lemma toContinuousMap_oscAlphaFractal {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (α : (Fin N → Fin 3) → OscillationSpace β)
    (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
    (f b : OscillationSpace β)
    (hfb : ∀ i : Fin 3, b.toContinuousMap (sgVertexPt i) = f.toContinuousMap (sgVertexPt i)) :
    (oscAlphaFractal hβ₀ α hα f b hfb).toContinuousMap =
      sgAlphaFractal (fun w ↦ (α w).toContinuousMap) (sgSupNorm_lt_one_of_osc_bound hβ₀ hα)
        f.toContinuousMap b.toContinuousMap hfb := rfl

/-- Implicit $\mathcal{C}^\beta(SG)$-norm perturbation inequality
$\|f^\alpha_{N,b} - f\|_{\mathcal{C}^\beta} \le
2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})
\|f^\alpha_{N,b} - b\|_{\mathcal{C}^\beta}$. -/
theorem norm_oscAlphaFractal_sub_le_mul {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (α : (Fin N → Fin 3) → OscillationSpace β)
    (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
    (f b : OscillationSpace β)
    (hfb : ∀ i : Fin 3, b.toContinuousMap (sgVertexPt i) = f.toContinuousMap (sgVertexPt i)) :
    ‖oscAlphaFractal hβ₀ α hα f b hfb - f‖ ≤
      (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) *
        ‖oscAlphaFractal hβ₀ α hα f b hfb - b‖ := by
  let g := oscAlphaFractal hβ₀ α hα f b hfb
  have hpow1 : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * β) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hβ₀.le)
  have hunif : ‖(g - f).toContinuousMap‖ ≤ sgOscSupNorm α * ‖(g - b).toContinuousMap‖ := by
    dsimp only [g]
    exact norm_sgAlphaFractal_sub_le_mul (fun w ↦ (α w).toContinuousMap)
      (sgSupNorm_lt_one_of_osc_bound hβ₀ hα) f.toContinuousMap b.toContinuousMap hfb
  have hgb_zero : (g - b).toContinuousMap (sgVertexPt 0) = 0 := by simp [g, hfb 0]
  have hgb_unif2 : 2 * ‖(g - b).toContinuousMap‖ ≤ ‖g - b‖ := by
    have h := norm_toContinuousMap_le_sgOscSeminorm_of_apply_eq_zero (g - b) hgb_zero
    rw [norm_oscillationSpace_eq]; linarith
  have hα_twice : 2 * sgOscSupNorm α ≤ sgOscSupNorm α + sgOscMaxNorm β α := by
    linarith [sgOscSupNorm_le_sgOscMaxNorm β α]
  rw [norm_oscillationSpace_eq, ← le_sub_iff_add_le']
  refine sgOscSeminorm_le_iff.mpr fun n ↦ ?_
  rw [le_sub_iff_add_le']
  by_cases hn : n ≤ N
  · have hdiv : sgTotalOsc n (g - f).toContinuousMap / sgOscWeight β n ≤
        2 * (2 : ℝ) ^ ((N : ℝ) * β) * ‖(g - f).toContinuousMap‖ := by
      calc sgTotalOsc n (g - f).toContinuousMap / sgOscWeight β n
          ≤ (2 * (3 : ℝ) ^ n * ‖(g - f).toContinuousMap‖) / sgOscWeight β n :=
            div_le_div_of_nonneg_right
              (sgTotalOsc_le_two_mul_three_pow_mul_norm n _) (sgOscWeight_pos β n).le
        _ = 2 * ((3 : ℝ) ^ n / sgOscWeight β n) * ‖(g - f).toContinuousMap‖ := by ring
        _ = 2 * (2 : ℝ) ^ ((n : ℝ) * β) * ‖(g - f).toContinuousMap‖ := by
            rw [three_pow_div_sgOscWeight]
        _ ≤ 2 * (2 : ℝ) ^ ((N : ℝ) * β) * ‖(g - f).toContinuousMap‖ := by gcongr; norm_num
    have hstep1 : ‖(g - f).toContinuousMap‖ +
        sgTotalOsc n (g - f).toContinuousMap / sgOscWeight β n ≤
        (2 : ℝ) ^ ((N : ℝ) * β) * ((2 * sgOscSupNorm α) * (2 * ‖(g - b).toContinuousMap‖)) := by
      calc ‖(g - f).toContinuousMap‖ + sgTotalOsc n (g - f).toContinuousMap / sgOscWeight β n
          ≤ (1 + 2 * (2 : ℝ) ^ ((N : ℝ) * β)) * ‖(g - f).toContinuousMap‖ := by linarith
        _ ≤ (4 * (2 : ℝ) ^ ((N : ℝ) * β)) * (sgOscSupNorm α * ‖(g - b).toContinuousMap‖) :=
            mul_le_mul (by linarith) hunif (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((N : ℝ) * β) * ((2 * sgOscSupNorm α) * (2 * ‖(g - b).toContinuousMap‖)) := by
            ring
    have hstep2 :
        (2 : ℝ) ^ ((N : ℝ) * β) * ((2 * sgOscSupNorm α) * (2 * ‖(g - b).toContinuousMap‖)) ≤
          (2 : ℝ) ^ ((N : ℝ) * β) * ((sgOscSupNorm α + sgOscMaxNorm β α) * ‖g - b‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hα_twice hgb_unif2 (mul_nonneg (by norm_num) (norm_nonneg _))
          (add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α)))
        (Real.rpow_nonneg (by norm_num) _)
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = N + m := ⟨n - N, by omega⟩
    have hrec := sgTotalOsc_alphaFractal_sub_level_le (m := m)
      (sgSupNorm_lt_one_of_osc_bound hβ₀ hα) f b hfb
    dsimp only [g] at hrec ⊢
    change sgTotalOsc (N + m) (g - f).toContinuousMap / sgOscWeight β (N + m) ≤
      (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α *
        (sgTotalOsc m (g - b).toContinuousMap / sgOscWeight β m) +
      (2 : ℝ) ^ ((N : ℝ) * β) * sgOscMaxNorm β α * ‖(g - b).toContinuousMap‖ at hrec
    have hunif_N : ‖(g - f).toContinuousMap‖ ≤
        (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α * ‖(g - b).toContinuousMap‖ := by
      calc ‖(g - f).toContinuousMap‖
          ≤ sgOscSupNorm α * ‖(g - b).toContinuousMap‖ := hunif
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α * ‖(g - b).toContinuousMap‖) :=
            le_mul_of_one_le_left
              (mul_nonneg (sgOscSupNorm_nonneg α) (norm_nonneg _)) hpow1
        _ = (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α * ‖(g - b).toContinuousMap‖ := by ring
    have h1 : ‖(g - b).toContinuousMap‖ +
        sgTotalOsc m (g - b).toContinuousMap / sgOscWeight β m ≤ ‖g - b‖ := by
      rw [norm_oscillationSpace_eq]
      exact add_le_add le_rfl (div_sgOscWeight_le_sgOscSeminorm (g - b) m)
    have h2 : ‖(g - b).toContinuousMap‖ ≤ ‖g - b‖ := norm_toContinuousMap_le (g - b)
    have hA_nonneg : 0 ≤ (2 : ℝ) ^ ((N : ℝ) * β) * sgOscSupNorm α :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sgOscSupNorm_nonneg α)
    have hB_nonneg : 0 ≤ (2 : ℝ) ^ ((N : ℝ) * β) * sgOscMaxNorm β α :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sgOscMaxNorm_nonneg β α)
    nlinarith

/-- Explicit $\mathcal{C}^\beta(SG)$-norm approximation bound
$\|f^\alpha_{N,b} - f\|_{\mathcal{C}^\beta} \le
\frac{2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 - 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
\|f - b\|_{\mathcal{C}^\beta}$. -/
theorem norm_oscAlphaFractal_sub_le {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (α : (Fin N → Fin 3) → OscillationSpace β)
    (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
    (f b : OscillationSpace β)
    (hfb : ∀ i : Fin 3, b.toContinuousMap (sgVertexPt i) = f.toContinuousMap (sgVertexPt i)) :
    ‖oscAlphaFractal hβ₀ α hα f b hfb - f‖ ≤
      (((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
        (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α))) * ‖f - b‖ := by
  let g := oscAlphaFractal hβ₀ α hα f b hfb
  let c : ℝ := (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)
  have hc₀ : 0 ≤ c :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α))
  have htri : ‖g - b‖ ≤ ‖g - f‖ + ‖f - b‖ := by
    rw [← sub_add_sub_cancel g f b]; exact norm_add_le (g - f) (f - b)
  have hstep : ‖g - f‖ ≤ c * (‖g - f‖ + ‖f - b‖) :=
    (norm_oscAlphaFractal_sub_le_mul hβ₀ α hα f b hfb).trans (mul_le_mul_of_nonneg_left htri hc₀)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hα)]; linarith

section FractalOpAPI

variable {N : ℕ} {β : ℝ} (hβ₀ : 0 < β)
  (α : (Fin N → Fin 3) → OscillationSpace β)
  (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
  (T : OscillationSpace β →L[ℝ] OscillationSpace β)
  (hT : ∀ (g : OscillationSpace β) (i : Fin 3),
    (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i))

/-- The Barnsley–Navascués fractal operator
$\mathcal{F}^\alpha_{N,T} : \mathcal{C}^\beta(SG) \to \mathcal{C}^\beta(SG)$ defined by
$\mathcal{F}^\alpha_{N,T}(f) = f^\alpha_{N, T f}$ for a bounded linear operator $T$ preserving
$V_0$. -/
noncomputable def oscFractalOp : OscillationSpace β →L[ℝ] OscillationSpace β :=
  let L : OscillationSpace β →ₗ[ℝ] OscillationSpace β :=
    { toFun := fun f ↦ oscAlphaFractal hβ₀ α hα f (T f) (hT f)
      map_add' := fun f₁ f₂ ↦ by
        ext1
        simp only [toContinuousMap_oscAlphaFractal, map_add, toContinuousMap_add]
        exact sgAlphaFractal_add (fun w ↦ (α w).toContinuousMap)
          (sgSupNorm_lt_one_of_osc_bound hβ₀ hα) f₁.toContinuousMap (T f₁).toContinuousMap
          f₂.toContinuousMap (T f₂).toContinuousMap (hT f₁) (hT f₂)
      map_smul' := fun r f ↦ by
        ext1
        simp only [RingHom.id_apply, toContinuousMap_oscAlphaFractal, map_smul,
          toContinuousMap_smul]
        exact sgAlphaFractal_smul (fun w ↦ (α w).toContinuousMap)
          (sgSupNorm_lt_one_of_osc_bound hβ₀ hα) r f.toContinuousMap (T f).toContinuousMap
          (hT f) }
  L.mkContinuous
    (1 + ((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) *
        ‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖) /
      (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)))
    (fun f ↦ by
      let c : ℝ := (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)
      have hc₀ : 0 ≤ c :=
        mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
          (add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α))
      have herr := norm_oscAlphaFractal_sub_le hβ₀ α hα f (T f) (hT f)
      have hdiff : ‖f - T f‖ ≤ ‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖ * ‖f‖ := by
        simpa only [sub_apply, ContinuousLinearMap.id_apply] using
          (ContinuousLinearMap.id ℝ (OscillationSpace β) - T).le_opNorm f
      have htri : ‖oscAlphaFractal hβ₀ α hα f (T f) (hT f)‖ - ‖f‖ ≤
          ‖oscAlphaFractal hβ₀ α hα f (T f) (hT f) - f‖ := norm_sub_norm_le _ _
      have hmul : (c / (1 - c)) * ‖f - T f‖ ≤
          (c / (1 - c)) * (‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg hc₀ (sub_pos.mpr hα).le)
      calc ‖L f‖
          = ‖oscAlphaFractal hβ₀ α hα f (T f) (hT f)‖ := rfl
        _ ≤ ‖f‖ + (c / (1 - c)) *
              (‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖ * ‖f‖) := by linarith
        _ = (1 + (c * ‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖) / (1 - c)) *
              ‖f‖ := by ring)

@[simp, grind =] theorem oscFractalOp_apply (f : OscillationSpace β) :
    oscFractalOp hβ₀ α hα T hT f = oscAlphaFractal hβ₀ α hα f (T f) (hT f) := rfl

theorem oscFractalOp_sgVertexPt (f : OscillationSpace β) (i : Fin 3) :
    (oscFractalOp hβ₀ α hα T hT f).toContinuousMap (sgVertexPt i) =
      f.toContinuousMap (sgVertexPt i) := by
  rw [oscFractalOp_apply, toContinuousMap_oscAlphaFractal]
  exact sgAlphaFractal_sgVertexPt _ _ _ _ _ i

theorem oscFractalOp_sgSubMap (f : OscillationSpace β) (w : Fin N → Fin 3)
    (u : sierpinskiGasket) :
    (oscFractalOp hβ₀ α hα T hT f).toContinuousMap (sgSubMap w u) =
      f.toContinuousMap (sgSubMap w u) +
        (α w).toContinuousMap u *
          ((oscFractalOp hβ₀ α hα T hT f).toContinuousMap u - (T f).toContinuousMap u) := by
  rw [oscFractalOp_apply, toContinuousMap_oscAlphaFractal]
  exact sgAlphaFractal_sgSubMap _ _ _ _ _ w u

/-- Implicit $\mathcal{C}^\beta(SG)$-norm perturbation inequality for $\mathcal{F}^\alpha_{N,T}$:
$\|\mathcal{F}^\alpha_{N,T}(f) - f\|_{\mathcal{C}^\beta} \le
2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})
\|\mathcal{F}^\alpha_{N,T}(f) - T f\|_{\mathcal{C}^\beta}$. -/
theorem oscFractalOp_sub_norm_le_self_sub (f : OscillationSpace β) :
    ‖oscFractalOp hβ₀ α hα T hT f - f‖ ≤
      (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) *
        ‖oscFractalOp hβ₀ α hα T hT f - T f‖ :=
  norm_oscAlphaFractal_sub_le_mul hβ₀ α hα f (T f) (hT f)

/-- Theorem 3.2(1): Perturbation error bound
$\|\mathcal{F}^\alpha_{N,T}(f) - f\|_{\mathcal{C}^\beta} \le
\frac{2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 - 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
\|f - T f\|_{\mathcal{C}^\beta}$. -/
theorem oscFractalOp_sub_norm_le (f : OscillationSpace β) :
    ‖oscFractalOp hβ₀ α hα T hT f - f‖ ≤
      (((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
        (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α))) * ‖f - T f‖ :=
  norm_oscAlphaFractal_sub_le hβ₀ α hα f (T f) (hT f)

/-- Theorem 3.2(1) remark: if $\|\alpha\|_{\mathcal{C}^\beta} = 0$, then
$\mathcal{F}^\alpha_{N,T} = \mathrm{Id}$. -/
theorem oscFractalOp_eq_id_of_sgOscMaxNorm_eq_zero (hα₀ : sgOscMaxNorm β α = 0) :
    oscFractalOp hβ₀ α hα T hT = ContinuousLinearMap.id ℝ (OscillationSpace β) := by
  have hsup0 : sgOscSupNorm α = 0 :=
    le_antisymm ((sgOscSupNorm_le_sgOscMaxNorm β α).trans_eq hα₀) (sgOscSupNorm_nonneg α)
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hle := oscFractalOp_sub_norm_le hβ₀ α hα T hT f
  rw [hsup0, hα₀, add_zero, mul_zero, zero_div, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Theorem 3.2(1) remark: if $T = \mathrm{Id}$, then
$\mathcal{F}^\alpha_{N,\mathrm{Id}} = \mathrm{Id}$. -/
theorem oscFractalOp_eq_id_of_eq_id (hTid : T = ContinuousLinearMap.id ℝ (OscillationSpace β)) :
    oscFractalOp hβ₀ α hα T hT = ContinuousLinearMap.id ℝ (OscillationSpace β) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hle := oscFractalOp_sub_norm_le hβ₀ α hα T hT f
  have hTf : T f = f := by rw [hTid, id_apply]
  rw [hTf, sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Theorem 3.2(2): Operator norm upper bound
$\|\mathcal{F}^\alpha_{N,T}\| \le 1 +
\frac{2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|\mathrm{Id} - T\|}
{1 - 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}$. -/
theorem opNorm_oscFractalOp_le :
    ‖oscFractalOp hβ₀ α hα T hT‖ ≤
      1 + ((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) *
        ‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖) /
        (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) := by
  let c : ℝ := (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)
  have hc₀ : 0 ≤ c :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α))
  have hC : 0 ≤ c / (1 - c) := div_nonneg hc₀ (sub_nonneg.mpr hα.le)
  have h := opNorm_le_one_add_mul_opNorm_id_sub (oscFractalOp hβ₀ α hα T hT) T hC
    (oscFractalOp_sub_norm_le hβ₀ α hα T hT)
  simpa only [c, div_mul_eq_mul_div] using h

/-- Theorem 3.2(3): Boundedness from below and injectivity of $\mathcal{F}^\alpha_{N,T}$ when
$2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\| < 1$. -/
theorem antilipschitz_and_injective_oscFractalOp
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    (∀ f : OscillationSpace β,
        ((1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖) /
          (1 + (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α))) * ‖f‖ ≤
          ‖oscFractalOp hβ₀ α hα T hT f‖) ∧
      Function.Injective (oscFractalOp hβ₀ α hα T hT) := by
  have hc₀ : 0 ≤ (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α))
  have h := antilipschitz_and_injective_of_perturbation (oscFractalOp hβ₀ α hα T hT) T
    hc₀ hcT (oscFractalOp_sub_norm_le_self_sub hβ₀ α hα T hT)
  exact ⟨h.1, h.2.2⟩

/-- Theorem 3.2(4): Topological automorphism
$\mathcal{C}^\beta(SG) \simeq_L \mathcal{C}^\beta(SG)$ induced by $\mathcal{F}^\alpha_{N,T}$
when $2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\| < 1$. -/
noncomputable def oscFractalOpEquiv
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    OscillationSpace β ≃L[ℝ] OscillationSpace β :=
  have hc₀ : 0 ≤ (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (add_nonneg (sgOscSupNorm_nonneg α) (sgOscMaxNorm_nonneg β α))
  casazzaChristensenEquivOfPerturbation (oscFractalOp hβ₀ α hα T hT) T
    hc₀ hα hcT (oscFractalOp_sub_norm_le_self_sub hβ₀ α hα T hT)

@[simp, grind =] theorem coe_oscFractalOpEquiv
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    (oscFractalOpEquiv hβ₀ α hα T hT hcT :
      OscillationSpace β →L[ℝ] OscillationSpace β) = oscFractalOp hβ₀ α hα T hT :=
  coe_casazzaChristensenEquivOfPerturbation _ T _ _ _
    (oscFractalOp_sub_norm_le_self_sub hβ₀ α hα T hT)

/-- Theorem 3.2(4) lower inverse norm bound:
$\frac{1 - 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 + 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\|}
\le \|(\mathcal{F}^\alpha_{N,T})^{-1}\|$. -/
theorem le_opNorm_oscFractalOpEquiv_symm
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
      (1 + (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖) ≤
      ‖((oscFractalOpEquiv hβ₀ α hα T hT hcT).symm :
        OscillationSpace β →L[ℝ] OscillationSpace β)‖ :=
  le_opNorm_casazzaChristensenEquivOfPerturbation_symm _ T _ _ _
    (oscFractalOp_sub_norm_le_self_sub hβ₀ α hα T hT)

/-- Theorem 3.2(4) upper inverse norm bound:
$\|(\mathcal{F}^\alpha_{N,T})^{-1}\| \le
\frac{1 + 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 - 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\|}$. -/
theorem opNorm_oscFractalOpEquiv_symm_le
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    ‖((oscFractalOpEquiv hβ₀ α hα T hT hcT).symm :
      OscillationSpace β →L[ℝ] OscillationSpace β)‖ ≤
      (1 + (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
        (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖) :=
  opNorm_casazzaChristensenEquivOfPerturbation_symm_le _ T _ _ _
    (oscFractalOp_sub_norm_le_self_sub hβ₀ α hα T hT)

/-- Theorem 3.2(5a): Every fixed point of $T$ is a fixed point of $\mathcal{F}^\alpha_{N,T}$. -/
theorem oscFractalOp_fixedPoint_of_fixedPoint {g : OscillationSpace β} (hg : T g = g) :
    oscFractalOp hβ₀ α hα T hT g = g := by
  have hle := oscFractalOp_sub_norm_le hβ₀ α hα T hT g
  rw [hg, sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Theorem 3.2(5b): If at least one scaling function $\alpha_w$ is nowhere zero on $SG$, then
every fixed point of $\mathcal{F}^\alpha_{N,T}$ is a fixed point of $T$. -/
theorem fixedPoint_of_oscFractalOp_fixedPoint
    (hα_nz : ∃ w : Fin N → Fin 3, ∀ x : sierpinskiGasket, (α w).toContinuousMap x ≠ 0)
    {g : OscillationSpace β} (hg : oscFractalOp hβ₀ α hα T hT g = g) :
    T g = g := by
  rcases hα_nz with ⟨w, hw_nz⟩
  ext1
  ext u
  have hsr := oscFractalOp_sgSubMap hβ₀ α hα T hT g w u
  rw [hg] at hsr
  have hprod : (α w).toContinuousMap u * (g.toContinuousMap u - (T g).toContinuousMap u) = 0 := by
    linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (hw_nz u))).symm

/-- Theorem 3.2(6): If $1$ belongs to the point spectrum of $T$ ($\exists f \ne 0,\, T f = f$),
then $1 \le \|\mathcal{F}^\alpha_{N,T}\|$. -/
theorem one_le_opNorm_oscFractalOp_of_fixedPoint
    (heig : ∃ f : OscillationSpace β, f ≠ 0 ∧ T f = f) :
    1 ≤ ‖oscFractalOp hβ₀ α hα T hT‖ :=
  one_le_norm_of_eigenvalue_one (oscFractalOp hβ₀ α hα T hT) T heig
    (fun _ hf ↦ oscFractalOp_fixedPoint_of_fixedPoint hβ₀ α hα T hT hf)

/-- Theorem 3.2(7): For $0 < \beta < \frac{\log 3}{\log 2}$ and
$2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\| < 1$,
$\mathcal{F}^\alpha_{N,T}$ is not a compact operator. -/
theorem not_isCompactOperator_oscFractalOp (hβ₁ : β < Real.log 3 / Real.log 2)
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    ¬ IsCompactOperator (oscFractalOp hβ₀ α hα T hT) := by
  rw [← coe_oscFractalOpEquiv hβ₀ α hα T hT hcT]
  exact not_isCompactOperator_of_equiv (oscFractalOpEquiv hβ₀ α hα T hT hcT)
    (not_finiteDimensional_oscillationSpace hβ₀ hβ₁)

/-- Theorem 3.2(8): When $2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\| < 1$,
$\mathcal{F}^\alpha_{N,T}$ is a Fredholm operator of index $0$. -/
theorem isFredholm_and_index_eq_zero_oscFractalOp
    (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1) :
    (oscFractalOp hβ₀ α hα T hT).IsFredholm ∧ (oscFractalOp hβ₀ α hα T hT).index = 0 := by
  rw [← coe_oscFractalOpEquiv hβ₀ α hα T hT hcT]
  exact isFredholm_and_index_eq_zero_of_equiv (oscFractalOpEquiv hβ₀ α hα T hT hcT)

/-- Unified statement of Theorem 3.2 (`\label{thm32}`, items 1–8) for the fractal operator
$\mathcal{F}^\alpha_{N,T}$ on the oscillation Banach space $\mathcal{C}^\beta(SG)$ for any
$\beta > 0$ (covering the full paper range $0 < \beta \le \frac{\log 3}{\log 2}$) under
$2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta}) < 1$; non-compactness (item 7)
additionally requires $\beta < \frac{\log 3}{\log 2}$ since $\mathcal{C}^{\log 3 / \log 2}(SG)$
consists solely of constant functions. -/
theorem theorem_3_2 :
    (∀ f : OscillationSpace β,
      ‖oscFractalOp hβ₀ α hα T hT f - f‖ ≤
        (((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
          (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α))) * ‖f - T f‖) ∧
    ((sgOscMaxNorm β α = 0 ∨ T = ContinuousLinearMap.id ℝ (OscillationSpace β)) →
      oscFractalOp hβ₀ α hα T hT = ContinuousLinearMap.id ℝ (OscillationSpace β)) ∧
    (‖oscFractalOp hβ₀ α hα T hT‖ ≤
      1 + ((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) *
        ‖ContinuousLinearMap.id ℝ (OscillationSpace β) - T‖) /
        (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α))) ∧
    ((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 →
      (∀ f : OscillationSpace β,
        ((1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖) /
          (1 + (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α))) * ‖f‖ ≤
          ‖oscFractalOp hβ₀ α hα T hT f‖) ∧
      Function.Injective (oscFractalOp hβ₀ α hα T hT)) ∧
    ((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 →
      ∃ e : OscillationSpace β ≃L[ℝ] OscillationSpace β,
        (e : OscillationSpace β →L[ℝ] OscillationSpace β) = oscFractalOp hβ₀ α hα T hT ∧
        (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
          (1 + (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖) ≤
          ‖(e.symm : OscillationSpace β →L[ℝ] OscillationSpace β)‖ ∧
        ‖(e.symm : OscillationSpace β →L[ℝ] OscillationSpace β)‖ ≤
          (1 + (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α)) /
            (1 - (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖)) ∧
    ((∀ g : OscillationSpace β, T g = g → oscFractalOp hβ₀ α hα T hT g = g) ∧
      ((∃ w : Fin N → Fin 3, ∀ x : sierpinskiGasket, (α w).toContinuousMap x ≠ 0) →
        ∀ g : OscillationSpace β, oscFractalOp hβ₀ α hα T hT g = g → T g = g)) ∧
    ((∃ f : OscillationSpace β, f ≠ 0 ∧ T f = f) → 1 ≤ ‖oscFractalOp hβ₀ α hα T hT‖) ∧
    (β < Real.log 3 / Real.log 2 →
      (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 →
      ¬ IsCompactOperator (oscFractalOp hβ₀ α hα T hT)) ∧
    ((2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 →
      (oscFractalOp hβ₀ α hα T hT).IsFredholm ∧ (oscFractalOp hβ₀ α hα T hT).index = 0) :=
  ⟨oscFractalOp_sub_norm_le hβ₀ α hα T hT,
    fun h ↦ h.elim (oscFractalOp_eq_id_of_sgOscMaxNorm_eq_zero hβ₀ α hα T hT)
      (oscFractalOp_eq_id_of_eq_id hβ₀ α hα T hT),
    opNorm_oscFractalOp_le hβ₀ α hα T hT,
    antilipschitz_and_injective_oscFractalOp hβ₀ α hα T hT,
    fun hcT ↦ ⟨oscFractalOpEquiv hβ₀ α hα T hT hcT,
      coe_oscFractalOpEquiv hβ₀ α hα T hT hcT,
      le_opNorm_oscFractalOpEquiv_symm hβ₀ α hα T hT hcT,
      opNorm_oscFractalOpEquiv_symm_le hβ₀ α hα T hT hcT⟩,
    ⟨fun _ hg ↦ oscFractalOp_fixedPoint_of_fixedPoint hβ₀ α hα T hT hg,
      fun hnz _ hg ↦ fixedPoint_of_oscFractalOp_fixedPoint hβ₀ α hα T hT hnz hg⟩,
    one_le_opNorm_oscFractalOp_of_fixedPoint hβ₀ α hα T hT,
    fun hβ₁ hcT ↦ not_isCompactOperator_oscFractalOp hβ₀ α hα T hT hβ₁ hcT,
    isFredholm_and_index_eq_zero_oscFractalOp hβ₀ α hα T hT⟩

end FractalOpAPI

/-- Concrete verification on $\mathcal{C}^1(SG)$ ($N = 1$, $\beta = 1 \in (0, \log 3 / \log 2]$,
$\alpha_w \equiv 1/8$, $T = \mathrm{Id}$) showing that all hypotheses of Theorem 3.2(4) hold while
the unscaled lower bound $\frac{1 - (\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 + (\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\|} = \frac{3}{5}$ displayed in
`main2.tex:286` strictly exceeds the true $2^{N\beta}$-scaled Casazza–Christensen lower bound
$\frac{1 - 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 + 2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\|} = \frac{1}{3}$ derived in
`main2.tex:386` (and symmetrically for the upper bounds, $\frac{5}{3} < 3$). -/
theorem theorem_3_2_item4_bound_comparison :
    ∃ (α : (Fin 1 → Fin 3) → OscillationSpace 1)
      (T : OscillationSpace 1 →L[ℝ] OscillationSpace 1),
      (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ Real.log 3 / Real.log 2 ∧
      α ≠ 0 ∧
      (∀ (g : OscillationSpace 1) (i : Fin 3),
        (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i)) ∧
      (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) < 1 ∧
      (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖ < 1 ∧
      (1 - (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α)) /
        (1 + (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖) <
        (1 - (sgOscSupNorm α + sgOscMaxNorm 1 α)) /
          (1 + (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖) ∧
      (1 + (sgOscSupNorm α + sgOscMaxNorm 1 α)) /
        (1 - (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖) <
        (1 + (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α)) /
          (1 - (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) *
            (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖) := by
  have hosc0 : ∀ n : ℕ,
      sgTotalOsc n (ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ)) = 0 := by
    intro n
    have hconst : ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ) =
        (0 : C(sierpinskiGasket, ℝ)) + ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ) := by
      ext x; simp
    rw [hconst, sgTotalOsc_add_const, sgTotalOsc_zero_fn]
  let cOsc : OscillationSpace 1 :=
    ⟨ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ),
      ⟨0, by rintro _ ⟨n, rfl⟩; dsimp only; rw [hosc0 n, zero_div]⟩⟩
  have hc_norm_cont : ‖cOsc.toContinuousMap‖ = 1 / 8 := by
    change ‖ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ)‖ = 1 / 8
    refine le_antisymm
      ((ContinuousMap.norm_le _ (by norm_num)).mpr fun _ ↦ by
        simp only [ContinuousMap.const_apply, Real.norm_eq_abs]; norm_num) ?_
    have hpt := (ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ)).norm_coe_le_norm (sgVertexPt 0)
    simp only [ContinuousMap.const_apply, Real.norm_eq_abs] at hpt
    linarith [abs_of_pos (show (0 : ℝ) < 1 / 8 by norm_num)]
  have hc_sem : sgOscSeminorm cOsc = 0 := by
    refine le_antisymm (sgOscSeminorm_le_iff.mpr fun n ↦ ?_) (sgOscSeminorm_nonneg cOsc)
    change sgTotalOsc n (ContinuousMap.const sierpinskiGasket (1 / 8 : ℝ)) / sgOscWeight 1 n ≤ 0
    rw [hosc0 n, zero_div]
  have hc_norm : ‖cOsc‖ = 1 / 8 := by
    rw [norm_oscillationSpace_eq, hc_norm_cont, hc_sem, add_zero]
  let α : (Fin 1 → Fin 3) → OscillationSpace 1 := fun _ ↦ cOsc
  have hsup : sgOscSupNorm α = 1 / 8 := by
    rw [sgOscSupNorm, sgSupNorm_def]
    simp only [α, hc_norm_cont, Finset.sup'_const]
  have hmax : sgOscMaxNorm 1 α = 1 / 8 := by
    rw [sgOscMaxNorm]
    simp only [α, hc_norm, Finset.sup'_const]
  have hβ₁ : (1 : ℝ) ≤ Real.log 3 / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
      (by rw [one_mul]; exact Real.log_le_log (by norm_num) (by norm_num))
  have hpow : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (1 : ℝ)) = 2 := by norm_num
  refine ⟨α, ContinuousLinearMap.id ℝ (OscillationSpace 1), zero_lt_one, hβ₁, ?_,
    fun g i ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congr_arg (fun f : (Fin 1 → Fin 3) → OscillationSpace 1 ↦
      (f ![0]).toContinuousMap (sgVertexPt 0)) h0
    change (1 / 8 : ℝ) = 0 at hval
    norm_num at hval
  · rw [hpow, hsup, hmax]; norm_num
  · rw [hpow, hsup, hmax, ContinuousLinearMap.norm_id]; norm_num
  · rw [hpow, hsup, hmax, ContinuousLinearMap.norm_id]; norm_num
  · rw [hpow, hsup, hmax, ContinuousLinearMap.norm_id]; norm_num

end OscillationFractalOperator

end Papers.arxiv_2508_14436

end

public section

namespace Papers.arxiv_2508_14436

open ContinuousLinearMap

section OscillationFractalOperatorErrata

private lemma norm_toContinuousMap_constOscillationSpace (β c : ℝ) :
    ‖(constOscillationSpace β c).toContinuousMap‖ = |c| := by
  change ‖ContinuousMap.const sierpinskiGasket c‖ = |c|
  refine le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun _ ↦ ?_) ?_
  · simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using
      (ContinuousMap.const sierpinskiGasket c).norm_coe_le_norm (sgVertexPt 0)

private lemma norm_constOscillationSpace (β c : ℝ) : ‖constOscillationSpace β c‖ = |c| := by
  rw [norm_oscillationSpace_eq, norm_toContinuousMap_constOscillationSpace]
  have hsem : sgOscSeminorm (constOscillationSpace β c) = 0 := by
    refine le_antisymm (sgOscSeminorm_le_iff.mpr fun n ↦ ?_) (sgOscSeminorm_nonneg _)
    have h0 : sgTotalOsc n (ContinuousMap.const sierpinskiGasket c) = 0 := by
      simpa using sgTotalOsc_add_const n 0 c
    change sgTotalOsc n (ContinuousMap.const sierpinskiGasket c) / sgOscWeight β n ≤ 0
    rw [h0, zero_div]
  rw [hsem, add_zero]

/-- At the upper endpoint $\beta = \frac{\log 3}{\log 2}$, every Barnsley–Navascués fractal
operator $\mathcal{F}^\alpha_{N,T}$ on $\mathcal{C}^{\log 3 / \log 2}(SG)$ is a compact operator
because $\mathcal{C}^{\log 3 / \log 2}(SG)$ is $1$-dimensional. -/
theorem isCompactOperator_oscFractalOp_log_three_div_log_two {N : ℕ}
    (hβ₀ : 0 < Real.log 3 / Real.log 2)
    (α : (Fin N → Fin 3) → OscillationSpace (Real.log 3 / Real.log 2))
    (hα : (2 : ℝ) ^ ((N : ℝ) * (Real.log 3 / Real.log 2)) *
      (sgOscSupNorm α + sgOscMaxNorm (Real.log 3 / Real.log 2) α) < 1)
    (T : OscillationSpace (Real.log 3 / Real.log 2) →L[ℝ]
      OscillationSpace (Real.log 3 / Real.log 2))
    (hT : ∀ (g : OscillationSpace (Real.log 3 / Real.log 2)) (i : Fin 3),
      (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i)) :
    IsCompactOperator (oscFractalOp hβ₀ α hα T hT) := by
  let F := oscFractalOp hβ₀ α hα T hT
  let e := oscillationSpaceEndpointLinearIsometryEquiv
  refine ⟨(fun c : ℝ ↦ F (e.symm c)) '' Set.Icc (-1 : ℝ) 1,
    isCompact_Icc.image (F.continuous.comp e.symm.continuous), ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun g hg ↦ ?_
  refine ⟨e g, ?_, congr_arg F (e.symm_apply_apply g)⟩
  rw [Metric.mem_ball, dist_zero_right] at hg
  have hnorm : |e g| ≤ 1 := by
    have he := e.norm_map g
    rw [Real.norm_eq_abs] at he
    linarith
  exact abs_le.mp hnorm

/-- Concrete witness at $\beta = \frac{\log 3}{\log 2}$ ($N = 1$, $\alpha_w \equiv 1/8$,
$T = \mathrm{Id}$) satisfying all standing and local hypotheses of Theorem 3.2(7)
(`main2.tex:198,290`), including $0 < \beta \le \frac{\log 3}{\log 2}$, nowhere-zero scaling, and
$2^{N\beta}(\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\| = \frac{3}{4} < 1$, for which
$\mathcal{F}^\alpha_{N,T}$ is compact. -/
theorem exists_isCompactOperator_oscFractalOp_counterexample :
    ∃ (N : ℕ) (β : ℝ) (hβ₀ : 0 < β) (_hβ₁ : β ≤ Real.log 3 / Real.log 2)
      (α : (Fin N → Fin 3) → OscillationSpace β)
      (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
      (T : OscillationSpace β →L[ℝ] OscillationSpace β)
      (hT : ∀ (g : OscillationSpace β) (i : Fin 3),
        (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i)),
      α ≠ 0 ∧
      (∀ (w : Fin N → Fin 3) (x : sierpinskiGasket), (α w).toContinuousMap x ≠ 0) ∧
      (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 ∧
      IsCompactOperator (oscFractalOp hβ₀ α hα T hT) := by
  let β : ℝ := Real.log 3 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ₀ : 0 < β := div_pos (Real.log_pos (by norm_num)) hlog2
  let α : (Fin 1 → Fin 3) → OscillationSpace β := fun _ ↦ constOscillationSpace β (1 / 8)
  have hsup : sgOscSupNorm α = 1 / 8 := by
    rw [sgOscSupNorm, sgSupNorm_def]
    simp only [α, norm_toContinuousMap_constOscillationSpace, Finset.sup'_const]
    norm_num
  have hmax : sgOscMaxNorm β α = 1 / 8 := by
    rw [sgOscMaxNorm]
    simp only [α, norm_constOscillationSpace, Finset.sup'_const]
    norm_num
  have hpow : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * β) = 3 := by
    rw [Nat.cast_one, one_mul, Real.rpow_def_of_pos (by norm_num),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by norm_num)]
  have hα : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1 := by
    rw [hpow, hsup, hmax]; norm_num
  let T := ContinuousLinearMap.id ℝ (OscillationSpace β)
  have hcT : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 := by
    rw [hpow, hsup, hmax, ContinuousLinearMap.norm_id]; norm_num
  refine ⟨1, β, hβ₀, le_rfl, α, hα, T, fun _ _ ↦ rfl, ?_, ?_, hcT,
    isCompactOperator_oscFractalOp_log_three_div_log_two hβ₀ α hα T fun _ _ ↦ rfl⟩
  · intro h0
    have hv := congr_arg (fun f : (Fin 1 → Fin 3) → OscillationSpace β ↦
      (f ![0]).toContinuousMap (sgVertexPt 0)) h0
    change (1 / 8 : ℝ) = 0 at hv; norm_num at hv
  · intro _ _; change (1 / 8 : ℝ) ≠ 0; norm_num

/-- Refutation of the unrestricted non-compactness statement of Theorem 3.2(7) (`main2.tex:290,413`)
across the full parameter range $0 < \beta \le \frac{\log 3}{\log 2}$ (`main2.tex:198`):
non-compactness requires the strict inequality $\beta < \frac{\log 3}{\log 2}$. -/
theorem not_theorem_3_2_item7_unrestricted :
    ¬ (∀ (N : ℕ) (β : ℝ) (hβ₀ : 0 < β) (_hβ₁ : β ≤ Real.log 3 / Real.log 2)
      (α : (Fin N → Fin 3) → OscillationSpace β)
      (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
      (T : OscillationSpace β →L[ℝ] OscillationSpace β)
      (hT : ∀ (g : OscillationSpace β) (i : Fin 3),
        (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i)),
      (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1 →
      ¬ IsCompactOperator (oscFractalOp hβ₀ α hα T hT)) := by
  intro hall
  rcases exists_isCompactOperator_oscFractalOp_counterexample with
    ⟨N, β, hβ₀, hβ₁, α, hα, T, hT, _, _, hcT, hcomp⟩
  exact hall N β hβ₀ hβ₁ α hα T hT hcT hcomp

private noncomputable def oscVertexEval1 (i : Fin 3) : OscillationSpace 1 →L[ℝ] ℝ :=
  let L : OscillationSpace 1 →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f.toContinuousMap (sgVertexPt i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 fun f ↦
    calc ‖L f‖
        = ‖f.toContinuousMap (sgVertexPt i)‖ := rfl
      _ ≤ ‖f.toContinuousMap‖ := f.toContinuousMap.norm_coe_le_norm (sgVertexPt i)
      _ ≤ ‖f‖ := norm_toContinuousMap_le f
      _ = 1 * ‖f‖ := (one_mul _).symm

@[simp] private lemma oscVertexEval1_apply (i : Fin 3) (f : OscillationSpace 1) :
    oscVertexEval1 i f = f.toContinuousMap (sgVertexPt i) :=
  rfl

/-- Bounded linear $V_0$-Lagrange interpolation operator
$P_0 f = \sum_{v_0 \in \mathrm{Fin}\,3} f(p_{v_0})\, \phi_{v_0}$ on $\mathcal{C}^1(SG)$. -/
noncomputable def oscVertexInterpOp1 : OscillationSpace 1 →L[ℝ] OscillationSpace 1 :=
  ∑ v₀ : Fin 3, (oscVertexEval1 v₀).smulRight (oscBasisKernel1 v₀)

/-- `oscVertexInterpOp1` agrees with every $g \in \mathcal{C}^1(SG)$ on the boundary vertices
$V_0$. -/
theorem oscVertexInterpOp1_sgVertexPt (g : OscillationSpace 1) (i : Fin 3) :
    (oscVertexInterpOp1 g).toContinuousMap (sgVertexPt i) =
      g.toContinuousMap (sgVertexPt i) := by
  rw [oscVertexInterpOp1, sum_apply, Fin.sum_univ_three]
  simp only [smulRight_apply, oscVertexEval1_apply, toContinuousMap_add, toContinuousMap_smul,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, oscBasisKernel1_sgVertexPt]
  fin_cases i <;> simp

private lemma oscVertexInterpOp1_const_one_midpoint :
    (oscVertexInterpOp1 (constOscillationSpace 1 1)).toContinuousMap
      (sgSubMap ![0] (sgVertexPt 1)) = 1 / 2 := by
  have heq : oscVertexInterpOp1 (constOscillationSpace 1 1) = ∑ v₀ : Fin 3, oscBasisKernel1 v₀ := by
    rw [oscVertexInterpOp1, sum_apply]
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [smulRight_apply, oscVertexEval1_apply]
    exact one_smul ℝ (oscBasisKernel1 v₀)
  rw [heq, Fin.sum_univ_three, toContinuousMap_add, toContinuousMap_add,
    ContinuousMap.add_apply, ContinuousMap.add_apply]
  simpa only [Fin.sum_univ_three] using sum_oscBasisKernel1_midpoint

/-- Concrete counterexample on $\mathcal{C}^1(SG)$ ($\beta = 1 \in (0, \log 3 / \log 2]$,
$T = P_0$, constant nowhere-zero scaling $\alpha_w \equiv -c$) satisfying all standing and local
hypotheses of Theorem 3.2(4) (`main2.tex:284–286`) for which
$\|(\mathcal{F}^\alpha_{N,T})^{-1}\|$ strictly exceeds the unscaled upper bound
$\frac{1 + (\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})}
{1 - (\|\alpha\|_\infty + \|\alpha\|_{\mathcal{C}^\beta})\|T\|}$ displayed in `main2.tex:286`. -/
theorem exists_opNorm_oscFractalOpEquiv_symm_gt_unscaled :
    ∃ (N : ℕ) (α : (Fin N → Fin 3) → OscillationSpace 1)
      (hα : (2 : ℝ) ^ ((N : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) < 1)
      (T : OscillationSpace 1 →L[ℝ] OscillationSpace 1)
      (hT : ∀ (g : OscillationSpace 1) (i : Fin 3),
        (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i))
      (hcT : (2 : ℝ) ^ ((N : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖ < 1),
      (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ Real.log 3 / Real.log 2 ∧
      α ≠ 0 ∧
      (∀ (w : Fin N → Fin 3) (x : sierpinskiGasket), (α w).toContinuousMap x ≠ 0) ∧
      (1 + (sgOscSupNorm α + sgOscMaxNorm 1 α)) /
        (1 - (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖) <
        ‖((oscFractalOpEquiv zero_lt_one α hα T hT hcT).symm :
          OscillationSpace 1 →L[ℝ] OscillationSpace 1)‖ := by
  let T := oscVertexInterpOp1
  have hT_pos : 0 < 1 + ‖T‖ := by linarith [norm_nonneg T]
  obtain ⟨N, hN_nat⟩ := exists_nat_gt (8 * (1 + ‖T‖))
  have hN_gt : 8 * (1 + ‖T‖) < (2 : ℝ) ^ N :=
    hN_nat.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  have h2N_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ ((N : ℝ) * (1 : ℝ)) = (2 : ℝ) ^ N := by
    rw [mul_one, Real.rpow_natCast]
  let c : ℝ := 1 / (4 * (2 : ℝ) ^ N * (1 + ‖T‖))
  have hc_pos : 0 < c := div_pos zero_lt_one (by positivity)
  let α : (Fin N → Fin 3) → OscillationSpace 1 := fun _ ↦ constOscillationSpace 1 (-c)
  have hsup : sgOscSupNorm α = c := by
    rw [sgOscSupNorm, sgSupNorm_def]
    simp only [α, norm_toContinuousMap_constOscillationSpace, abs_neg, abs_of_pos hc_pos,
      Finset.sup'_const]
  have hmax : sgOscMaxNorm 1 α = c := by
    rw [sgOscMaxNorm]
    simp only [α, norm_constOscillationSpace, abs_neg, abs_of_pos hc_pos, Finset.sup'_const]
  have h2Nc_eq : (2 : ℝ) ^ N * (2 * c) = 1 / (2 * (1 + ‖T‖)) := by
    dsimp only [c]; field_simp [h2N_pos.ne', hT_pos.ne']; ring
  have hα : (2 : ℝ) ^ ((N : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) < 1 := by
    rw [hpow, hsup, hmax, ← two_mul, h2Nc_eq, div_lt_one (by positivity)]
    linarith [norm_nonneg T]
  have hcT : (2 : ℝ) ^ ((N : ℝ) * (1 : ℝ)) * (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖ < 1 := by
    rw [hpow, hsup, hmax, ← two_mul, h2Nc_eq, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith [norm_nonneg T]
  have hβ₁ : (1 : ℝ) ≤ Real.log 3 / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
      (by rw [one_mul]; exact Real.log_le_log (by norm_num) (by norm_num))
  let h : OscillationSpace 1 := constOscillationSpace 1 1
  have hh_norm : ‖h‖ = 1 := by simp [h, norm_constOscillationSpace]
  let e := oscFractalOpEquiv zero_lt_one α hα T oscVertexInterpOp1_sgVertexPt hcT
  let g : OscillationSpace 1 := e.symm h
  have hFg : oscFractalOp zero_lt_one α hα T oscVertexInterpOp1_sgVertexPt g = h := by
    rw [← coe_oscFractalOpEquiv zero_lt_one α hα T oscVertexInterpOp1_sgVertexPt hcT]
    exact e.apply_symm_apply h
  have hg_v0 : ∀ v₀ : Fin 3, g.toContinuousMap (sgVertexPt v₀) = 1 := fun v₀ ↦ by
    have hv := oscFractalOp_sgVertexPt zero_lt_one α hα T oscVertexInterpOp1_sgVertexPt g v₀
    rw [hFg] at hv; exact hv.symm
  have hTg : T g = T h := by
    dsimp only [T, oscVertexInterpOp1]
    rw [sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [smulRight_apply, smulRight_apply, oscVertexEval1_apply, oscVertexEval1_apply, hg_v0 v₀]
    rfl
  have hg_sub : ∀ (w : Fin N → Fin 3) (u : sierpinskiGasket),
      g.toContinuousMap (sgSubMap w u) = 1 + c * (1 - (T h).toContinuousMap u) := by
    intro w u
    have hsr := oscFractalOp_sgSubMap zero_lt_one α hα T oscVertexInterpOp1_sgVertexPt g w u
    rw [hFg, hTg] at hsr
    change (1 : ℝ) = g.toContinuousMap (sgSubMap w u) + (-c) * (1 - (T h).toContinuousMap u) at hsr
    linarith
  let m₀₁ : sierpinskiGasket := sgSubMap ![0] (sgVertexPt 1)
  have hg_at_p0 (w : Fin N → Fin 3) : g.toContinuousMap (sgSubMap w (sgVertexPt 0)) = 1 := by
    have hp0 : (T h).toContinuousMap (sgVertexPt 0) = 1 := oscVertexInterpOp1_sgVertexPt h 0
    rw [hg_sub w (sgVertexPt 0), hp0]; ring
  have hg_at_mid (w : Fin N → Fin 3) : g.toContinuousMap (sgSubMap w m₀₁) = 1 + c / 2 := by
    have hmid : (T h).toContinuousMap m₀₁ = 1 / 2 := oscVertexInterpOp1_const_one_midpoint
    rw [hg_sub w m₀₁, hmid]; ring
  have hunif_lb : 1 + c / 2 ≤ ‖g.toContinuousMap‖ := by
    have hpt := g.toContinuousMap.norm_coe_le_norm (sgSubMap (fun _ : Fin N ↦ 0) m₀₁)
    rw [hg_at_mid, Real.norm_eq_abs, abs_of_pos (by linarith)] at hpt
    exact hpt
  have hsem_lb : (2 : ℝ) ^ N * (c / 2) ≤ sgOscSeminorm g := by
    have hcell (w : Fin N → Fin 3) : c / 2 ≤ sgCellOsc g.toContinuousMap w := by
      have habs := abs_sub_le_sgCellOsc g.toContinuousMap w m₀₁ (sgVertexPt 0)
      rw [hg_at_mid, hg_at_p0, show 1 + c / 2 - 1 = c / 2 by ring,
        abs_of_pos (by linarith)] at habs
      exact habs
    have htot : (3 : ℝ) ^ N * (c / 2) ≤ sgTotalOsc N g.toContinuousMap := by
      calc (3 : ℝ) ^ N * (c / 2)
          = ∑ _w : Fin N → Fin 3, (c / 2) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ w : Fin N → Fin 3, sgCellOsc g.toContinuousMap w :=
              Finset.sum_le_sum fun w _ ↦ hcell w
        _ = sgTotalOsc N g.toContinuousMap := rfl
    have hdiv := div_le_div_of_nonneg_right htot (sgOscWeight_pos 1 N).le
    have htr := three_pow_div_sgOscWeight 1 N
    rw [mul_one, Real.rpow_natCast] at htr
    calc (2 : ℝ) ^ N * (c / 2)
        = ((3 : ℝ) ^ N * (c / 2)) / sgOscWeight 1 N := by rw [← htr, mul_div_right_comm]
      _ ≤ sgTotalOsc N g.toContinuousMap / sgOscWeight 1 N := hdiv
      _ ≤ sgOscSeminorm g := div_sgOscWeight_le_sgOscSeminorm g N
  have hop_lb : 1 + ((2 : ℝ) ^ N + 1) * (c / 2) ≤
      ‖(e.symm : OscillationSpace 1 →L[ℝ] OscillationSpace 1)‖ := by
    have hnorm_g : 1 + ((2 : ℝ) ^ N + 1) * (c / 2) ≤ ‖g‖ := by
      rw [norm_oscillationSpace_eq]; linarith
    have hop := (e.symm : OscillationSpace 1 →L[ℝ] OscillationSpace 1).le_opNorm h
    rw [hh_norm, mul_one] at hop
    exact hnorm_g.trans hop
  have hunscaled_ub :
      (1 + (sgOscSupNorm α + sgOscMaxNorm 1 α)) /
        (1 - (sgOscSupNorm α + sgOscMaxNorm 1 α) * ‖T‖) <
        1 + ((2 : ℝ) ^ N + 1) * (c / 2) := by
    rw [hsup, hmax, ← two_mul]
    have h2cT_le : 2 * c * ‖T‖ ≤ (2 : ℝ) ^ N * (2 * c) * ‖T‖ :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) h2N_ge1) (norm_nonneg T)
    have h2cT_half : 2 * c * ‖T‖ < 1 / 2 :=
      calc 2 * c * ‖T‖
          ≤ (2 : ℝ) ^ N * (2 * c) * ‖T‖ := h2cT_le
        _ = (1 / (2 * (1 + ‖T‖))) * ‖T‖ := by rw [h2Nc_eq]
        _ < (1 / (2 * (1 + ‖T‖))) * (1 + ‖T‖) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [hT_pos.ne']
    have hden_pos : 0 < 1 - 2 * c * ‖T‖ := by linarith
    rw [div_lt_iff₀ hden_pos]
    calc 1 + 2 * c
        = 1 - 2 * c * ‖T‖ + 8 * (1 + ‖T‖) * (c / 4) := by ring
      _ < 1 - 2 * c * ‖T‖ + (2 : ℝ) ^ N * (c / 4) := by
          linarith [mul_lt_mul_of_pos_right hN_gt (show 0 < c / 4 by positivity)]
      _ < 1 - 2 * c * ‖T‖ + ((2 : ℝ) ^ N + 1) * (c / 2) * (1 / 2) := by
          have : ((2 : ℝ) ^ N + 1) * (c / 2) * (1 / 2) = (2 : ℝ) ^ N * (c / 4) + c / 4 := by ring
          linarith
      _ < 1 - 2 * c * ‖T‖ + ((2 : ℝ) ^ N + 1) * (c / 2) * (1 - 2 * c * ‖T‖) := by
          have hmul : ((2 : ℝ) ^ N + 1) * (c / 2) * (1 / 2) <
              ((2 : ℝ) ^ N + 1) * (c / 2) * (1 - 2 * c * ‖T‖) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
          linarith
      _ = (1 + ((2 : ℝ) ^ N + 1) * (c / 2)) * (1 - 2 * c * ‖T‖) := by ring
  refine ⟨N, α, hα, T, oscVertexInterpOp1_sgVertexPt, hcT, zero_lt_one, hβ₁, ?_, ?_,
    hunscaled_ub.trans_le hop_lb⟩
  · intro h0
    have hv := congr_arg (fun f : (Fin N → Fin 3) → OscillationSpace 1 ↦
      (f (fun _ ↦ 0)).toContinuousMap (sgVertexPt 0)) h0
    change -c = 0 at hv; linarith
  · intro _ _; change -c ≠ 0; linarith

/-- Refutation of the unscaled two-sided inverse operator-norm bound displayed in Theorem 3.2(4)
(`main2.tex:286`): the $2^{N\beta}$ factor derived in `main2.tex:386`
(`opNorm_oscFractalOpEquiv_symm_le`) cannot be omitted. -/
theorem not_theorem_3_2_item4_unscaled_bound :
    ¬ (∀ (N : ℕ) (β : ℝ) (hβ₀ : 0 < β) (_hβ₁ : β ≤ Real.log 3 / Real.log 2)
      (α : (Fin N → Fin 3) → OscillationSpace β)
      (hα : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) < 1)
      (T : OscillationSpace β →L[ℝ] OscillationSpace β)
      (hT : ∀ (g : OscillationSpace β) (i : Fin 3),
        (T g).toContinuousMap (sgVertexPt i) = g.toContinuousMap (sgVertexPt i))
      (hcT : (2 : ℝ) ^ ((N : ℝ) * β) * (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖ < 1),
      (1 - (sgOscSupNorm α + sgOscMaxNorm β α)) /
        (1 + (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖) ≤
        ‖((oscFractalOpEquiv hβ₀ α hα T hT hcT).symm :
          OscillationSpace β →L[ℝ] OscillationSpace β)‖ ∧
      ‖((oscFractalOpEquiv hβ₀ α hα T hT hcT).symm :
        OscillationSpace β →L[ℝ] OscillationSpace β)‖ ≤
        (1 + (sgOscSupNorm α + sgOscMaxNorm β α)) /
          (1 - (sgOscSupNorm α + sgOscMaxNorm β α) * ‖T‖)) := by
  intro hall
  rcases exists_opNorm_oscFractalOpEquiv_symm_gt_unscaled with
    ⟨N, α, hα, T, hT, hcT, hβ₀, hβ₁, _, _, hgt⟩
  exact not_le_of_gt hgt (hall N 1 hβ₀ hβ₁ α hα T hT hcT).2

end OscillationFractalOperatorErrata

end Papers.arxiv_2508_14436

end
