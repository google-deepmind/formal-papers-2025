module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16468.FixedStepsize
public import Papers.arxiv_2510_16468.Smoothness

import Papers.arxiv_2510_16468.Geometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2510_16468.SmoothnessExamples

/-!
# Sublinear Convergence Rate for Fixed-Stepsize $(L_0, L_1)$-Frank–Wolfe

Formalization of the scalar sublinear recurrence lemma, the `O(1 / (k + 3))` sublinear convergence
rate for fixed-stepsize $(L_0, L_1)$-Frank–Wolfe on general convex $(L_0, L_1)$-smooth objectives
over compact convex sets in real Hilbert spaces `E`, and a joint 2D logistic-ball witness from
A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions*
(`arXiv:2510.16468v5`, compiled source `FW_L0,L1.tex`, Section 5).

## Main declarations

- **Scalar recurrence lemmas**:
  `Papers.arxiv_2510_16468.sublinear_recurrence_le`,
  `Papers.arxiv_2510_16468.sublinear_recurrence_le_all`,
  `Papers.arxiv_2510_16468.sublinear_mixed_recurrence_le`.
- **Trajectory gradient boundedness**:
  `Papers.arxiv_2510_16468.bddAbove_norm_gradient_traj_of_isCompact`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.bddAbove_norm_gradient`.
- **Sublinear convergence rates**:
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_prefix_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_prefix_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_diam_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_diam_of_isL0L1Smooth`.
- **Joint 2D intended-domain witness**:
  `Papers.arxiv_2510_16468.exists_theorem3_logistic_ball_witness`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 5, Lemma 5 (`FW_L0,L1.tex`, lines 666–697):
  `Papers.arxiv_2510_16468.sublinear_recurrence_le`,
  `Papers.arxiv_2510_16468.sublinear_recurrence_le_all`,
  `Papers.arxiv_2510_16468.sublinear_mixed_recurrence_le`.
- Section 5, Theorem 3 (`FW_L0,L1.tex`, lines 699–810) and Section 2, Table 1
  (`FW_L0,L1.tex`, lines 120–163):
  `Papers.arxiv_2510_16468.bddAbove_norm_gradient_traj_of_isCompact`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.bddAbove_norm_gradient`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_prefix_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_prefix_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_diam_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_diam_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.exists_theorem3_logistic_ball_witness`.

Note: Both Lemma 5 and Theorem 3 hold as stated, and generalize to `0 ≤ L₀`, nonnegative residuals
`0 ≤ h j`, and finite-prefix gradient suprema. In the source proof of Theorem 3, the Case 2
descent display (`FW_L0,L1.tex`, lines 769–773) and the ensuing squared-gap substitution omit a
minus sign on the negative inner product term, and the global induction combines the `α_k = 1`
branch with the uniform upper bound `Kmax = 2 * Real.exp 1 * D ^ 2 * (L₀ + L₁ * sup_j ‖∇f(x_j)‖)`
via `sublinear_mixed_recurrence_le`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped Gradient InnerProductSpace RealInnerProductSpace

/-! ### Scalar recurrence lemmas -/

section ScalarRecurrence

private lemma mul_one_sub_div_le_quarter {x Kmax : ℝ} (hK : 0 < Kmax) :
    x * (1 - x / Kmax) ≤ Kmax / 4 := by
  have hsq : 0 ≤ (x - Kmax / 2) ^ 2 / Kmax := div_nonneg (sq_nonneg _) hK.le
  have hid : Kmax / 4 - (x - Kmax / 2) ^ 2 / Kmax = x * (1 - x / Kmax) := by
    field_simp
    ring
  linarith

private lemma quadratic_step_bound {a b Kmax d : ℝ} (hK : 0 < Kmax) (ha0 : 0 ≤ a)
    (hd : 0 < d) (ha_le : a ≤ Kmax / d) (hb : b ≤ a * (1 - a / Kmax)) :
    b ≤ Kmax / (d + 1) := by
  have hd1 : 0 < d + 1 := by linarith
  rcases le_or_gt a (Kmax / (d + 1)) with hle | hgt
  · have hsub : 1 - a / Kmax ≤ 1 := by linarith [div_nonneg ha0 hK.le]
    exact hb.trans ((mul_le_of_le_one_right ha0 hsub).trans hle)
  · have hdiv : 1 / (d + 1) ≤ a / Kmax := by
      rw [div_le_div_iff₀ hd1 hK]
      have hmul := (div_lt_iff₀ hd1).1 hgt
      linarith
    have hsub : 1 - a / Kmax ≤ d / (d + 1) := by
      have hid : 1 - 1 / (d + 1) = d / (d + 1) := by field_simp; ring
      linarith
    have hmul1 : a * (1 - a / Kmax) ≤ a * (d / (d + 1)) :=
      mul_le_mul_of_nonneg_left hsub ha0
    have hmul2 : a * (d / (d + 1)) ≤ (Kmax / d) * (d / (d + 1)) :=
      mul_le_mul_of_nonneg_right ha_le (div_nonneg hd.le hd1.le)
    have hcancel : (Kmax / d) * (d / (d + 1)) = Kmax / (d + 1) := by
      field_simp [hd.ne', hd1.ne']
    exact hb.trans (hmul1.trans (hmul2.trans_eq hcancel))

/-- **Finite-horizon scalar sublinear recurrence.** If `0 < Kmax`, `h j ≥ 0`, and
`h (j + 1) ≤ h j * (1 - h j / Kmax)` for all `j ≤ N`, then `h (k + 1) ≤ Kmax / (k + 3)` for all
`k ≤ N`. -/
theorem sublinear_recurrence_le {h : ℕ → ℝ} {Kmax : ℝ} {N : ℕ}
    (hK : 0 < Kmax) (h_nonneg : ∀ j ≤ N, 0 ≤ h j)
    (hrec : ∀ j ≤ N, h (j + 1) ≤ h j * (1 - h j / Kmax)) :
    ∀ k ≤ N, h (k + 1) ≤ Kmax / ((k : ℝ) + 3) := by
  intro k
  induction k with
  | zero =>
    intro h0N
    have hq : h 1 ≤ Kmax / 4 := (hrec 0 h0N).trans (mul_one_sub_div_le_quarter hK)
    have h43 : Kmax / 4 ≤ Kmax / ((0 : ℝ) + 3) :=
      div_le_div_of_nonneg_left hK.le (by norm_num) (by norm_num)
    simpa using hq.trans h43
  | succ k ih =>
    intro hkN
    have ih_k := ih (Nat.le_of_succ_le hkN)
    have hstep := quadratic_step_bound hK (h_nonneg (k + 1) hkN) (by positivity) ih_k
      (hrec (k + 1) hkN)
    refine hstep.trans_eq ?_
    congr 1
    push_cast
    ring

/-- **Global scalar sublinear recurrence.** If `0 < Kmax`, `0 ≤ h j`, and
`h (j + 1) ≤ h j * (1 - h j / Kmax)` for all `j : ℕ`, then `h (k + 1) ≤ Kmax / (k + 3)` for all
`k : ℕ`. -/
theorem sublinear_recurrence_le_all {h : ℕ → ℝ} {Kmax : ℝ}
    (hK : 0 < Kmax) (h_nonneg : ∀ j : ℕ, 0 ≤ h j)
    (hrec : ∀ j : ℕ, h (j + 1) ≤ h j * (1 - h j / Kmax)) (k : ℕ) :
    h (k + 1) ≤ Kmax / ((k : ℝ) + 3) :=
  sublinear_recurrence_le hK (fun j _ ↦ h_nonneg j) (fun j _ ↦ hrec j) k le_rfl

/-- **Mixed scalar sublinear recurrence.** If `0 < Kmax`, `0 ≤ h j`, and at every step `j : ℕ`
either `h (j + 1) ≤ Kmax / 4 ∧ h (j + 1) ≤ h j / 2` or `h (j + 1) ≤ h j * (1 - h j / Kmax)`,
then `h k ≤ Kmax / (k + 3)` for every `k ≥ 1`. -/
theorem sublinear_mixed_recurrence_le {h : ℕ → ℝ} {Kmax : ℝ}
    (hK : 0 < Kmax) (h_nonneg : ∀ j : ℕ, 0 ≤ h j)
    (hrec : ∀ j : ℕ,
      (h (j + 1) ≤ Kmax / 4 ∧ h (j + 1) ≤ h j / 2) ∨
      h (j + 1) ≤ h j * (1 - h j / Kmax))
    {k : ℕ} (hk : 1 ≤ k) :
    h k ≤ Kmax / ((k : ℝ) + 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have h0 : h 1 ≤ Kmax / 4 := by
      rcases hrec 0 with ⟨h1, _⟩ | h2
      · exact h1
      · exact h2.trans (mul_one_sub_div_le_quarter hK)
    exact h0.trans_eq (by norm_num)
  | succ m ih =>
    have ihm : h (m + 1) ≤ Kmax / (((m + 1 : ℕ) : ℝ) + 3) := ih (Nat.le_add_left 1 m)
    rcases hrec (m + 1) with ⟨_, hhalf⟩ | hquad
    · have h1 : h (m + 1 + 1) ≤ (Kmax / (((m + 1 : ℕ) : ℝ) + 3)) / 2 :=
        hhalf.trans (div_le_div_of_nonneg_right ihm zero_le_two)
      have h2 : (Kmax / (((m + 1 : ℕ) : ℝ) + 3)) / 2 =
          Kmax / (2 * (((m + 1 : ℕ) : ℝ) + 3)) := by
        rw [div_div, mul_comm (((m + 1 : ℕ) : ℝ) + 3) 2]
      have h3 : Kmax / (2 * (((m + 1 : ℕ) : ℝ) + 3)) ≤
          Kmax / (((m + 1 + 1 : ℕ) : ℝ) + 3) := by
        refine div_le_div_of_nonneg_left hK.le (by positivity) ?_
        push_cast
        linarith
      exact h1.trans (h2.trans_le h3)
    · have hstep := quadratic_step_bound hK (h_nonneg (m + 1)) (by positivity) ihm hquad
      refine hstep.trans_eq ?_
      congr 1
      push_cast
      ring

end ScalarRecurrence

/-! ### Boundedness of trajectory gradients on compact sets -/

section GradientBoundedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along any sequence `x : ℕ → E` remaining in a compact set `Q` for a function `f` with
continuous gradient, the trajectory gradient norms `Set.range (fun j ↦ ‖gradient f (x j)‖)` are
bounded above. -/
theorem bddAbove_norm_gradient_traj_of_isCompact {Q : Set E} {f : E → ℝ} {x : ℕ → E}
    (hcomp : IsCompact Q) (hcont : Continuous (gradient f)) (hx : ∀ j : ℕ, x j ∈ Q) :
    BddAbove (Set.range fun j ↦ ‖gradient f (x j)‖) := by
  have hsub : (Set.range fun j ↦ ‖gradient f (x j)‖) ⊆ (fun y ↦ ‖gradient f y‖) '' Q := by
    rintro _ ⟨j, rfl⟩
    exact ⟨x j, hx j, rfl⟩
  exact (hcomp.image hcont.norm).bddAbove.mono hsub

/-- For any fixed-stepsize $(L_0, L_1)$-Frank–Wolfe trajectory on a compact convex set `Q` with
`0 ≤ L₀`, `0 ≤ L₁`, and continuous `gradient f`, the trajectory gradient norms are bounded above.
-/
theorem IsL0L1FWTraj.bddAbove_norm_gradient {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ}
    {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hcomp : IsCompact Q)
    (hQ : Convex ℝ Q) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hcont : Continuous (gradient f)) :
    BddAbove (Set.range fun j ↦ ‖gradient f (x j)‖) :=
  bddAbove_norm_gradient_traj_of_isCompact hcomp hcont (htraj.mem hQ hL₀ hL₁)

end GradientBoundedness

/-! ### Sublinear convergence rates -/

section SublinearRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem sublinear_rate_prefix_core {Q : Set E} {f : E → ℝ} {L₀ L₁ D : ℝ}
    {xStar : E} {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hdiff : Differentiable ℝ f)
    (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn f Q xStar) (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hD : 0 ≤ D)
    (hub : ∀ u v : E, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
      (L₀ + L₁ * ‖gradient f u‖) / 2 * Real.exp (L₁ * ‖u - v‖) * ‖u - v‖ ^ 2)
    (hdesc : ∀ j : ℕ, f (x (j + 1)) - f (x j) ≤
      (⟪gradient f (x j), s j - x j⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x j) (s j))
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k})) /
        ((k : ℝ) + 3) := by
  set S : Set ℝ := (fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k}
  set G : ℝ := sSup S
  set Kmax : ℝ := 2 * Real.exp 1 * D ^ 2 * (L₀ + L₁ * G)
  have hS_bdd : BddAbove S := ((Set.finite_lt_nat k).image _).bddAbove
  have hG_ge : ∀ j < k, ‖gradient f (x j)‖ ≤ G := fun j hj ↦ le_csSup hS_bdd ⟨j, hj, rfl⟩
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hG_nn : 0 ≤ G := (norm_nonneg (gradient f (x 0))).trans (hG_ge 0 hk_pos)
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hxk : x k ∈ Q := htraj.mem hQ hL₀ hL₁.le k
    have hxeq : x k = xStar := sub_eq_zero.1 (norm_le_zero_iff.1 (hdiam (x k) hxk xStar hxStar))
    have hK_nn : 0 ≤ Kmax := by positivity
    rw [hxeq, sub_self]
    exact div_nonneg hK_nn (by positivity)
  · have hLG_nn : 0 ≤ L₀ + L₁ * G := add_nonneg hL₀ (mul_nonneg hL₁.le hG_nn)
    rcases hLG_nn.eq_or_lt with hLG_zero | hLG_pos
    · have hG_zero : G = 0 := by
        have hL₁G : L₁ * G = 0 := by linarith [mul_nonneg hL₁.le hG_nn]
        exact (mul_eq_zero.1 hL₁G).resolve_left hL₁.ne'
      have hgrad0 : gradient f (x 0) = 0 :=
        norm_eq_zero.1 (le_antisymm ((hG_ge 0 hk_pos).trans_eq hG_zero) (norm_nonneg _))
      have hconst : ∀ m : ℕ, x m = x 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [htraj.step_eq m, l0l1FWStep_def, ih, l0l1FWStepSize_def, hgrad0,
            inner_zero_left, neg_zero, zero_div, min_eq_right zero_le_one, zero_smul, add_zero]
      have hx0 : x 0 ∈ Q := htraj.mem hQ hL₀ hL₁.le 0
      have hfgap0 : f (x 0) - f xStar ≤ -⟪gradient f (x 0), s 0 - x 0⟫_ℝ := by
        rw [← frankWolfeGapGrad_eq_neg_inner_of_isLMO (htraj.s_mem 0) (htraj.lmo 0)]
        exact frankWolfeGapGrad_ge_sub hconv (hdiff (x 0)) hx0 hxStar
          (bddAbove_frankWolfeGapGrad_of_isLMO (htraj.lmo 0))
      have hf0 : f (x 0) - f xStar = 0 :=
        le_antisymm (by simpa [hgrad0] using hfgap0) (sub_nonneg.2 (hmin hx0))
      have hK_nn : 0 ≤ Kmax := by positivity
      rw [hconst k, hf0]
      exact div_nonneg hK_nn (by positivity)
    · have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hK_pos : 0 < Kmax := by positivity
      let h : ℕ → ℝ := fun j ↦ if j ≤ k then f (x j) - f xStar else 0
      have h_nn : ∀ j : ℕ, 0 ≤ h j := fun j ↦ by
        dsimp only [h]
        split_ifs with hjk
        · exact sub_nonneg.2 (hmin (htraj.mem hQ hL₀ hL₁.le j))
        · exact le_rfl
      have h_step : ∀ j : ℕ,
          (h (j + 1) ≤ Kmax / 4 ∧ h (j + 1) ≤ h j / 2) ∨
          h (j + 1) ≤ h j * (1 - h j / Kmax) := fun j ↦ by
        by_cases hjk : j < k
        · have hj_le : j ≤ k := hjk.le
          have hj1_le : j + 1 ≤ k := hjk
          have hj_eq : h j = f (x j) - f xStar := ite_eq_left_iff.2 (fun hc ↦ absurd hj_le hc)
          have hj1_eq : h (j + 1) = f (x (j + 1)) - f xStar :=
            ite_eq_left_iff.2 (fun hc ↦ absurd hj1_le hc)
          rw [hj_eq, hj1_eq]
          set α : ℝ := l0l1FWStepSize f L₀ L₁ (x j) (s j)
          set d : E := s j - x j
          set g : E := gradient f (x j)
          set a : ℝ := L₀ + L₁ * ‖g‖
          have hxj : x j ∈ Q := htraj.mem hQ hL₀ hL₁.le j
          have hsj : s j ∈ Q := htraj.s_mem j
          have hd_le : ‖d‖ ≤ D := hdiam (s j) hsj (x j) hxj
          have hg_le : ‖g‖ ≤ G := hG_ge j hjk
          have ha_nn : 0 ≤ a := by positivity
          have ha_le : a ≤ L₀ + L₁ * G := by dsimp [a]; gcongr
          have hK_step : 2 * Real.exp 1 * a * ‖d‖ ^ 2 ≤ Kmax := by
            calc 2 * Real.exp 1 * a * ‖d‖ ^ 2
                ≤ 2 * Real.exp 1 * (L₀ + L₁ * G) * D ^ 2 := by gcongr
              _ = Kmax := by dsimp [Kmax]; ring
          have hfgap : f (x j) - f xStar ≤ -⟪g, d⟫_ℝ := by
            rw [← frankWolfeGapGrad_eq_neg_inner_of_isLMO hsj (htraj.lmo j)]
            exact frankWolfeGapGrad_ge_sub hconv (hdiff (x j)) hxj hxStar
              (bddAbove_frankWolfeGapGrad_of_isLMO (htraj.lmo j))
          have hf_nn : 0 ≤ f (x j) - f xStar := sub_nonneg.2 (hmin hxj)
          rcases (l0l1FWStepSize_le_one f L₀ L₁ (x j) (s j)).eq_or_lt with hα1 | hα_lt
          · refine Or.inl ⟨?_, ?_⟩
            · have hx_next : x (j + 1) = x j + d := by
                rw [htraj.step_eq j, l0l1FWStep_def,
                  show l0l1FWStepSize f L₀ L₁ (x j) (s j) = 1 from hα1, one_smul]
              have hnorm_next : ‖x j - x (j + 1)‖ = ‖d‖ := by
                rw [hx_next, sub_add_cancel_left, norm_neg]
              have hmul_le : L₁ * ‖x j - x (j + 1)‖ ≤ 1 := by
                have hm := l0l1FWStepSize_mul_le_one hL₀ hL₁ (htraj.lmo j) hxj
                change α * (L₁ * ‖d‖) ≤ 1 at hm
                have hα1' : α = 1 := hα1
                rw [hα1', one_mul, ← hnorm_next] at hm
                exact hm
              have hexp_le : Real.exp (L₁ * ‖x j - x (j + 1)‖) ≤ Real.exp 1 :=
                Real.exp_le_exp.2 hmul_le
              have hupper := hub (x j) (x (j + 1))
              rw [hx_next, add_sub_cancel_left] at hupper
              have hnorm_d : ‖x j - (x j + d)‖ = ‖d‖ := by rw [← hx_next, hnorm_next]
              rw [hnorm_d] at hupper
              have hmono : a / 2 * Real.exp (L₁ * ‖d‖) * ‖d‖ ^ 2 ≤
                  a / 2 * Real.exp 1 * ‖d‖ ^ 2 := by
                rw [← hnorm_next]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (div_nonneg ha_nn zero_le_two))
                  (sq_nonneg _)
              have hbound : f (x (j + 1)) - f xStar ≤ a / 2 * Real.exp 1 * ‖d‖ ^ 2 := by
                have hupper' : f (x (j + 1)) ≤ f (x j) + ⟪g, d⟫_ℝ +
                    a / 2 * Real.exp (L₁ * ‖d‖) * ‖d‖ ^ 2 := by
                  rw [hx_next]
                  exact hupper
                linarith
              exact hbound.trans (by linarith)
            · have hd_j := hdesc j
              change f (x (j + 1)) - f (x j) ≤ (⟪g, d⟫_ℝ / 2) * α at hd_j
              have hα1' : α = 1 := hα1
              rw [hα1', mul_one] at hd_j
              linarith
          · refine Or.inr ?_
            by_cases hden : a * ‖d‖ ^ 2 * Real.exp 1 = 0
            · have hzero_prod : a = 0 ∨ ‖d‖ ^ 2 = 0 := by
                rcases mul_eq_zero.1 hden with h1 | hexp0
                · exact mul_eq_zero.1 h1
                · exact absurd hexp0 hexp_pos.ne'
              have hf0 : f (x j) - f xStar = 0 := by
                rcases hzero_prod with ha0 | hd0
                · have hg0 : g = 0 := by
                    have hL₁g : L₁ * ‖g‖ = 0 := by
                      have : L₀ + L₁ * ‖g‖ = 0 := ha0
                      linarith [mul_nonneg hL₁.le (norm_nonneg g)]
                    exact norm_eq_zero.1 ((mul_eq_zero.1 hL₁g).resolve_left hL₁.ne')
                  have hinner0 : -⟪g, d⟫_ℝ = 0 := by simp [hg0]
                  linarith
                · have hd_zero : d = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hd0)
                  have hinner0 : -⟪g, d⟫_ℝ = 0 := by simp [hd_zero]
                  linarith
              have hα0 : α = 0 := by
                dsimp only [α]
                rw [l0l1FWStepSize_def]
                change min 1 (-⟪g, d⟫_ℝ / (a * ‖d‖ ^ 2 * Real.exp 1)) = 0
                rw [hden, div_zero, min_eq_right zero_le_one]
              have hx_eq : x (j + 1) = x j := by
                rw [htraj.step_eq j, l0l1FWStep_def]
                change x j + α • d = x j
                rw [hα0, zero_smul, add_zero]
              rw [hx_eq, hf0]
              norm_num
            · have hden_pos : 0 < a * ‖d‖ ^ 2 * Real.exp 1 :=
                lt_of_le_of_ne (by positivity) (Ne.symm hden)
              have h2den_pos : 0 < 2 * Real.exp 1 * a * ‖d‖ ^ 2 := by linarith
              have hα_eq : α = -⟪g, d⟫_ℝ / (a * ‖d‖ ^ 2 * Real.exp 1) :=
                l0l1FWStepSize_eq_of_lt_one hα_lt
              have hdesc_sq : (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) ≤
                  f (x j) - f (x (j + 1)) := by
                have hd_j := hdesc j
                change f (x (j + 1)) - f (x j) ≤ (⟪g, d⟫_ℝ / 2) * α at hd_j
                rw [hα_eq, show (⟪g, d⟫_ℝ / 2) * (-⟪g, d⟫_ℝ / (a * ‖d‖ ^ 2 * Real.exp 1)) =
                  -((-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2)) by field_simp] at hd_j
                linarith
              have hsq_gap : (f (x j) - f xStar) ^ 2 ≤ (-⟪g, d⟫_ℝ) ^ 2 :=
                pow_le_pow_left₀ hf_nn hfgap 2
              have hdiv1 : (f (x j) - f xStar) ^ 2 / Kmax ≤
                  (f (x j) - f xStar) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg _) h2den_pos hK_step
              have hdiv2 : (f (x j) - f xStar) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) ≤
                  (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) :=
                div_le_div_of_nonneg_right hsq_gap h2den_pos.le
              have hdrop : (f (x j) - f xStar) ^ 2 / Kmax ≤ f (x j) - f (x (j + 1)) :=
                hdiv1.trans (hdiv2.trans hdesc_sq)
              have hid : (f (x j) - f xStar) * (1 - (f (x j) - f xStar) / Kmax) =
                  (f (x j) - f xStar) - (f (x j) - f xStar) ^ 2 / Kmax := by
                field_simp [hK_pos.ne']
              linarith
        · have hj1_gt : ¬ (j + 1 ≤ k) := by omega
          have hj1_eq : h (j + 1) = 0 := ite_eq_right_iff.2 (fun hc ↦ absurd hc hj1_gt)
          rw [hj1_eq]
          exact Or.inl ⟨div_nonneg hK_pos.le (by norm_num), div_nonneg (h_nn j) zero_le_two⟩
      have hk_res := sublinear_mixed_recurrence_le hK_pos h_nn h_step hk
      simpa [h, le_rfl] using hk_res

/-- **Sharp finite-prefix sublinear convergence rate** for locally `(L₀, L₁)`-smooth convex
objectives with `0 < L₁`: for every `k ≥ 1`, `f (x k) - f xStar` is bounded by
`2 * Real.exp 1 * D ^ 2 * (L₀ + L₁ * sSup_{j < k} ‖gradient f (x j)‖) / (k + 3)`. -/
theorem IsL0L1FWTraj.sublinear_rate_prefix_of_isLocalL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ D : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₁ : 0 < L₁) (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hD : 0 ≤ D)
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k})) /
        ((k : ℝ) + 3) :=
  sublinear_rate_prefix_core htraj hf.nonneg_left hL₁ hf.differentiable hQ hconv hxStar hmin
    hdiam hD hf.apply_le_add_inner_add_exp_mul_norm_sq
    (htraj.descent_le_of_isLocalL0L1Smooth hf hL₁ hQ) hk

/-- **Sharp finite-prefix sublinear convergence rate** for convex `(L₀, L₁)`-smooth objectives
(`IsL0L1Smooth`) with `0 ≤ L₀` and `0 < L₁`. -/
theorem IsL0L1FWTraj.sublinear_rate_prefix_of_isL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ D : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hQ : Convex ℝ Q)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hD : 0 ≤ D)
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k})) /
        ((k : ℝ) + 3) :=
  sublinear_rate_prefix_core htraj hL₀ hL₁ hf.differentiable hQ
    (hf.convexOn.subset (subset_univ Q) hQ) hxStar hmin hdiam hD
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀ hL₁.le)
    (htraj.descent_le_of_isL0L1Smooth hf hL₀ hL₁ hQ) hk

private lemma lift_prefix_rate_to_range
    {f : E → ℝ} {L₀ L₁ D : ℝ} {xStar : E} {x : ℕ → E} {k : ℕ}
    (hL₁ : 0 < L₁) (hD : 0 ≤ D) (hk : 1 ≤ k)
    (hbdd : BddAbove (Set.range fun j ↦ ‖gradient f (x j)‖))
    (hpref : f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k})) /
        ((k : ℝ) + 3)) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) /
        ((k : ℝ) + 3) := by
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hne : ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k}).Nonempty :=
    ⟨‖gradient f (x 0)‖, 0, hk_pos, rfl⟩
  have hsub : (fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k} ⊆
      Set.range (fun j ↦ ‖gradient f (x j)‖) := by
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hsup : sSup ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k}) ≤
      sSup (Set.range fun j ↦ ‖gradient f (x j)‖) :=
    csSup_le_csSup hbdd hne hsub
  have hexp_nn : 0 ≤ 2 * Real.exp 1 * D ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le) (pow_nonneg hD 2)
  have hnum : 2 * Real.exp 1 * D ^ 2 *
      (L₀ + L₁ * sSup ((fun j ↦ ‖gradient f (x j)‖) '' {j : ℕ | j < k})) ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) :=
    mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left hsup hL₁.le]) hexp_nn
  exact hpref.trans (div_le_div_of_nonneg_right hnum (by positivity))

/-- **Sublinear convergence rate** for fixed-stepsize $(L_0, L_1)$-Frank–Wolfe on locally
`(L₀, L₁)`-smooth convex objectives with `0 < L₁` over a compact convex set `Q` of norm diameter
at most `D ≥ 0`: for every `k ≥ 1`,
`f (x k) - f xStar ≤ 2 * Real.exp 1 * D ^ 2 * (L₀ + L₁ * sSup_j ‖gradient f (x j)‖) / (k + 3)`.
-/
theorem IsL0L1FWTraj.sublinear_rate_of_isLocalL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ D : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hcomp : IsCompact Q) (hQ : Convex ℝ Q)
    (hconv : ConvexOn ℝ Q f) (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₁ : 0 < L₁)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hD : 0 ≤ D)
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) /
        ((k : ℝ) + 3) := by
  have hbdd := bddAbove_norm_gradient_traj_of_isCompact hcomp hf.continuous_gradient
    (htraj.mem hQ hf.nonneg_left hL₁.le)
  have hpref :=
    htraj.sublinear_rate_prefix_of_isLocalL0L1Smooth hf hL₁ hQ hconv hxStar hmin hdiam hD hk
  exact lift_prefix_rate_to_range hL₁ hD hk hbdd hpref

/-- **Sublinear convergence rate** for fixed-stepsize $(L_0, L_1)$-Frank–Wolfe on convex
`(L₀, L₁)`-smooth objectives (`IsL0L1Smooth`) with `0 ≤ L₀` and `0 < L₁` over a compact convex set
`Q` of norm diameter at most `D ≥ 0`. -/
theorem IsL0L1FWTraj.sublinear_rate_of_isL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ D : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hcomp : IsCompact Q) (hQ : Convex ℝ Q)
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hD : 0 ≤ D)
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * D ^ 2 *
        (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) /
        ((k : ℝ) + 3) := by
  have hbdd := bddAbove_norm_gradient_traj_of_isCompact hcomp
    (continuous_gradient_of_convexOn hf.convexOn hf.differentiable)
    (htraj.mem hQ hL₀ hL₁.le)
  have hpref :=
    htraj.sublinear_rate_prefix_of_isL0L1Smooth hf hL₀ hL₁ hQ hxStar hmin hdiam hD hk
  exact lift_prefix_rate_to_range hL₁ hD hk hbdd hpref

/-- Diameter specialization (`D = Metric.diam Q`) of
`IsL0L1FWTraj.sublinear_rate_of_isLocalL0L1Smooth` for compact convex `Q`. -/
theorem IsL0L1FWTraj.sublinear_rate_diam_of_isLocalL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hcomp : IsCompact Q) (hQ : Convex ℝ Q)
    (hconv : ConvexOn ℝ Q f) (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₁ : 0 < L₁)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * Metric.diam Q ^ 2 *
        (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) /
        ((k : ℝ) + 3) :=
  htraj.sublinear_rate_of_isLocalL0L1Smooth hcomp hQ hconv hf hL₁ hxStar hmin
    (fun _ ha _ hb ↦ norm_sub_le_diam_of_isCompact hcomp ha hb) Metric.diam_nonneg hk

/-- Diameter specialization (`D = Metric.diam Q`) of
`IsL0L1FWTraj.sublinear_rate_of_isL0L1Smooth` for compact convex `Q`. -/
theorem IsL0L1FWTraj.sublinear_rate_diam_of_isL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hcomp : IsCompact Q) (hQ : Convex ℝ Q)
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      2 * Real.exp 1 * Metric.diam Q ^ 2 *
        (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) /
        ((k : ℝ) + 3) :=
  htraj.sublinear_rate_of_isL0L1Smooth hcomp hQ hf hL₀ hL₁ hxStar hmin
    (fun _ ha _ hb ↦ norm_sub_le_diam_of_isCompact hcomp ha hb) Metric.diam_nonneg hk

end SublinearRates

/-! ### Joint 2D intended-domain witness -/

section Witnesses

private lemma norm_single_zero_fin2 :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

/-- **Joint 2D intended-domain witness for sublinear convergence.** On `EuclideanSpace ℝ (Fin 2)`
with `Q = Metric.closedBall 0 1` and logistic loss `x ↦ Real.log (1 + Real.exp (-⟪e₀, x⟫_ℝ))`,
all hypotheses of the sublinear convergence theorem hold jointly with `f xStar < f (x 0)` and
the `O(1 / (k + 3))` bound holds for all `k ≥ 1`. -/
theorem exists_theorem3_logistic_ball_witness :
    ∃ (L₀ L₁ D : ℝ) (xStar : EuclideanSpace ℝ (Fin 2)) (x s : ℕ → EuclideanSpace ℝ (Fin 2)),
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
      let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.log (1 + Real.exp (-⟪e₀, x⟫_ℝ))
      0 ≤ L₀ ∧ 0 < L₁ ∧ 0 ≤ D ∧ IsCompact Q ∧ Convex ℝ Q ∧ ConvexOn ℝ Q f ∧
        IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        xStar ∈ Q ∧ IsMinOn f Q xStar ∧ (∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) ∧
        IsL0L1FWTraj Q f L₀ L₁ x s ∧ BddAbove (Set.range fun j ↦ ‖gradient f (x j)‖) ∧
        f xStar < f (x 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          f (x k) - f xStar ≤
            2 * Real.exp 1 * D ^ 2 *
              (L₀ + L₁ * sSup (Set.range fun j ↦ ‖gradient f (x j)‖)) / ((k : ℝ) + 3) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.log (1 + Real.exp (-⟪e₀, x⟫_ℝ))
  let L₀ : ℝ := 0
  let L₁ : ℝ := 2
  let D : ℝ := 2
  let xStar : EuclideanSpace ℝ (Fin 2) := e₀
  obtain ⟨x, s, hx0_eq, htraj⟩ := exists_isL0L1FWTraj_of_isCompact (isCompact_closedBall 0 1)
    f L₀ L₁ (Metric.mem_closedBall_self zero_le_one)
  have hcomp : IsCompact Q := isCompact_closedBall 0 1
  have hQ : Convex ℝ Q := convex_closedBall 0 1
  have hconv_Q : ConvexOn ℝ Q f := (convexOn_logisticLoss e₀).subset (subset_univ Q) hQ
  have hloc : IsLocalL0L1Smooth L₀ L₁ f :=
    (isLocalL0L1Smooth_logisticLoss e₀).mono le_rfl
      (by rw [he₀, mul_one]; linarith [Real.exp_one_lt_d9])
  have hsmooth : IsL0L1Smooth L₀ L₁ f :=
    (isL0L1Smooth_logisticLoss e₀).mono le_rfl (by rw [he₀]; norm_num [L₁])
  have hxStar : xStar ∈ Q := by simp [Q, xStar, he₀]
  have hmin : IsMinOn f Q xStar := fun z hz ↦ by
    have hinner : ⟪e₀, z⟫_ℝ ≤ 1 :=
      (real_inner_le_norm e₀ z).trans (by rw [he₀, one_mul]; simpa [Q] using hz)
    have hstar : ⟪e₀, xStar⟫_ℝ = 1 := by simp [xStar, he₀]
    exact Real.log_le_log (by positivity)
      (by linarith [Real.exp_le_exp.2 (by linarith : -⟪e₀, xStar⟫_ℝ ≤ -⟪e₀, z⟫_ℝ)])
  have hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D := fun a ha b hb ↦
    (norm_sub_le a b).trans (by
      linarith [(by simpa [Q] using ha : ‖a‖ ≤ 1), (by simpa [Q] using hb : ‖b‖ ≤ 1)])
  have hbdd : BddAbove (Set.range fun j ↦ ‖gradient f (x j)‖) :=
    bddAbove_norm_gradient_traj_of_isCompact hcomp hloc.continuous_gradient
      (htraj.mem hQ le_rfl (by norm_num))
  have hstrict : f xStar < f (x 0) := by
    rw [hx0_eq]
    refine Real.log_lt_log (by positivity) ?_
    have hexp := Real.exp_lt_exp.2 (by simp [xStar, he₀] :
      -⟪e₀, xStar⟫_ℝ < -⟪e₀, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
    linarith
  refine ⟨L₀, L₁, D, xStar, x, s, le_rfl, by norm_num, by norm_num, hcomp, hQ, hconv_Q, hloc,
    hsmooth, hxStar, hmin, hdiam, htraj, hbdd, hstrict, fun k hk ↦ ?_⟩
  exact htraj.sublinear_rate_of_isLocalL0L1Smooth hcomp hQ hconv_Q hloc (by norm_num) hxStar hmin
    hdiam (by norm_num) hk

end Witnesses

end Papers.arxiv_2510_16468

end
