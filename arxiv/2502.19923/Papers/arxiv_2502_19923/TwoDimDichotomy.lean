module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19923.TwoDimLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Step Comparability or Non-Vanishing Dichotomy in Dimension Two

Proof of the two-dimensional geometric dichotomy for substochastic product families: for both the
maximum operator $F_{\max}$ and the minimum operator $F_{\min}$ and any initial vector
$\varepsilon \in \mathbb{R}^2$, either $F^n(\varepsilon) \neq \mathbf{0}$ for all $n \ge 0$ or
$F^2(\varepsilon)$ is componentwise comparable with $\mathbf{0}$.

## Main declarations

- `Papers.arxiv_2502_19923.pfrMax2_eventually_comparable_or_never_zero`: two-step comparability
  or non-vanishing dichotomy for $F_{\max}$ (`Lemma \ref{2d-comp-soon}`).
- `Papers.arxiv_2502_19923.pfrMin2_eventually_comparable_or_never_zero`: dual two-step
  comparability or non-vanishing dichotomy for $F_{\min}$ (`Lemma \ref{2d-comp-soon-min}`).

## Source correspondence

Corresponds to `2d-case.tex`:
- `2d-case.tex:71-165` (`Lemma \ref{2d-comp-soon}`):
  `pfrMax2_eventually_comparable_or_never_zero`.
- `2d-case.tex:266-352` (`Lemma \ref{2d-comp-soon-min}`):
  `pfrMin2_eventually_comparable_or_never_zero`.

## Formalization Notes

- Both `Lemma \ref{2d-comp-soon}` (`2d-case.tex:76`) and `Lemma \ref{2d-comp-soon-min}`
  (`2d-case.tex:271`) state "Exactly one of the two statements holds", which is false when a
  non-zero trajectory becomes comparable with $\mathbf{0}$ within two steps without ever hitting
  $\mathbf{0}$. This module formalizes the mathematically sound inclusive disjunction (`∨`) used in
  `TwoDimDecidability.lean`, while `Errata.lean` gives standard-Lean-axiom counterexamples refuting
  the literal exclusive-or (`Xor`) formulation (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_19923

/-! ### Private Quadrant, Angle, and Kernel-Line Helpers -/

private lemma substoch_fst_nonneg {r : RowVec2} (hs : IsSubstochasticRow2 r) : 0 ≤ r.1 := by
  let F : ProductFamily2 := {
    rows1 := {r}, rows2 := {r},
    rows1_nonempty := Finset.singleton_nonempty r,
    rows2_nonempty := Finset.singleton_nonempty r,
    rows1_substoch := fun s hs' ↦ by rw [Finset.mem_singleton.mp hs']; exact hs,
    rows2_substoch := fun s hs' ↦ by rw [Finset.mem_singleton.mp hs']; exact hs }
  have hle : (0 : Fin 2 → ℝ) ≤ ![1, 0] := by
    intro i; fin_cases i <;> simp
  have hmono := pfrMax2_mono F hle 0
  rw [pfrMax2_zero, pfrMax2_apply_zero] at hmono
  simp only [Pi.zero_apply, evalRow2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at hmono
  exact Rat.cast_nonneg.mp hmono

private lemma substoch_snd_nonneg {r : RowVec2} (hs : IsSubstochasticRow2 r) : 0 ≤ r.2 := by
  let F : ProductFamily2 := {
    rows1 := {r}, rows2 := {r},
    rows1_nonempty := Finset.singleton_nonempty r,
    rows2_nonempty := Finset.singleton_nonempty r,
    rows1_substoch := fun s hs' ↦ by rw [Finset.mem_singleton.mp hs']; exact hs,
    rows2_substoch := fun s hs' ↦ by rw [Finset.mem_singleton.mp hs']; exact hs }
  have hle : (0 : Fin 2 → ℝ) ≤ ![0, 1] := by
    intro i; fin_cases i <;> simp
  have hmono := pfrMax2_mono F hle 0
  rw [pfrMax2_zero, pfrMax2_apply_zero] at hmono
  simp only [Pi.zero_apply, evalRow2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add] at hmono
  exact Rat.cast_nonneg.mp hmono

private def swapRow2' (r : RowVec2) : RowVec2 :=
  (r.2, r.1)

private lemma evalRow2_swap' (r : RowVec2) (v : Fin 2 → ℝ) :
    evalRow2 (swapRow2' r) (swap2 v) = evalRow2 r v := by
  simp only [evalRow2_apply, swapRow2', swap2_apply_zero, swap2_apply_one]
  ring

private def nonnegNonZero2 (r : RowVec2) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r ≠ (0, 0)

private lemma nonnegNonZero2.pos_or_pos {r : RowVec2} (hr : nonnegNonZero2 r) :
    0 < r.1 ∨ 0 < r.2 := by
  by_contra h
  push Not at h
  exact hr.2.2 (Prod.ext (le_antisymm h.1 hr.1) (le_antisymm h.2 hr.2.1))

private lemma nonnegNonZero2.swap {r : RowVec2} (hr : nonnegNonZero2 r) :
    nonnegNonZero2 (swapRow2' r) := by
  refine ⟨hr.2.1, hr.1, fun h ↦ hr.2.2 ?_⟩
  ext
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

private lemma nonnegNonZero2_of_substoch {r : RowVec2} (hs : IsSubstochasticRow2 r)
    (hnz : r ≠ (0, 0)) : nonnegNonZero2 r :=
  ⟨substoch_fst_nonneg hs, substoch_snd_nonneg hs, hnz⟩

private def inQ2 (v : Fin 2 → ℝ) : Prop :=
  v 0 ≤ 0 ∧ 0 ≤ v 1

private def inQ4 (v : Fin 2 → ℝ) : Prop :=
  0 ≤ v 0 ∧ v 1 ≤ 0

private lemma inQ2_swap2_iff' (v : Fin 2 → ℝ) : inQ2 (swap2 v) ↔ inQ4 v := by
  simp only [inQ2, inQ4, swap2_apply_zero, swap2_apply_one]
  exact and_comm

private def angleLe2' (r r' : RowVec2) : Prop :=
  r'.1 * r.2 ≤ r.1 * r'.2

private def angleLt2' (r r' : RowVec2) : Prop :=
  r'.1 * r.2 < r.1 * r'.2

private lemma angleLe2'_refl (r : RowVec2) : angleLe2' r r :=
  le_rfl

private lemma angleLe2'_total (r r' : RowVec2) : angleLe2' r r' ∨ angleLe2' r' r :=
  le_total (r'.1 * r.2) (r.1 * r'.2)

private lemma angleLt2'_iff_not_angleLe2' (r r' : RowVec2) :
    angleLt2' r r' ↔ ¬ angleLe2' r' r :=
  lt_iff_not_ge

private lemma angleLe2'.not_angleLt2' {r r' : RowVec2} (h : angleLe2' r r') :
    ¬ angleLt2' r' r :=
  not_lt.mpr h

private lemma angleLt2'.angleLe2' {r r' : RowVec2} (h : angleLt2' r r') : angleLe2' r r' :=
  le_of_lt h

private lemma angleLe2'_swap_iff (r r' : RowVec2) :
    angleLe2' (swapRow2' r') (swapRow2' r) ↔ angleLe2' r r' := by
  simp only [angleLe2', swapRow2']
  constructor <;> intro h <;> linarith

private lemma angleLt2'_swap_iff (r r' : RowVec2) :
    angleLt2' (swapRow2' r') (swapRow2' r) ↔ angleLt2' r r' := by
  simp only [angleLt2', swapRow2']
  constructor <;> intro h <;> linarith

private lemma angleLe2_trans' {r₁ r₂ r₃ : RowVec2}
    (h₁ : nonnegNonZero2 r₁) (h₂ : nonnegNonZero2 r₂) (h₃ : nonnegNonZero2 r₃)
    (h12 : angleLe2' r₁ r₂) (h23 : angleLe2' r₂ r₃) : angleLe2' r₁ r₃ := by
  dsimp only [angleLe2'] at h12 h23 ⊢
  rw [← sub_nonpos]
  have h1x : 0 ≤ r₁.1 := h₁.1
  have h1y : 0 ≤ r₁.2 := h₁.2.1
  have h3x : 0 ≤ r₃.1 := h₃.1
  have h3y : 0 ≤ r₃.2 := h₃.2.1
  rcases h₂.pos_or_pos with h2x | h2y
  · refine nonpos_of_mul_nonpos_right ?_ h2x
    have hmul1 : r₃.1 * (r₂.1 * r₁.2) ≤ r₃.1 * (r₁.1 * r₂.2) := by nlinarith
    have hmul2 : r₁.1 * (r₃.1 * r₂.2) ≤ r₁.1 * (r₂.1 * r₃.2) := by nlinarith
    linarith [show r₃.1 * (r₁.1 * r₂.2) = r₁.1 * (r₃.1 * r₂.2) by ring,
      show (r₃.1 * r₁.2 - r₁.1 * r₃.2) * r₂.1 =
        r₃.1 * (r₂.1 * r₁.2) - r₁.1 * (r₂.1 * r₃.2) by ring]
  · refine nonpos_of_mul_nonpos_right ?_ h2y
    have hmul1 : r₁.2 * (r₃.1 * r₂.2) ≤ r₁.2 * (r₂.1 * r₃.2) := by nlinarith
    have hmul2 : r₃.2 * (r₂.1 * r₁.2) ≤ r₃.2 * (r₁.1 * r₂.2) := by nlinarith
    linarith [show r₁.2 * (r₂.1 * r₃.2) = r₃.2 * (r₂.1 * r₁.2) by ring,
      show (r₃.1 * r₁.2 - r₁.1 * r₃.2) * r₂.2 =
        r₁.2 * (r₃.1 * r₂.2) - r₃.2 * (r₁.1 * r₂.2) by ring]

private lemma angleLt2_of_angleLt2_of_angleLe2' {r₁ r₂ r₃ : RowVec2}
    (h₁ : nonnegNonZero2 r₁) (h₂ : nonnegNonZero2 r₂) (h₃ : nonnegNonZero2 r₃)
    (h12 : angleLt2' r₁ r₂) (h23 : angleLe2' r₂ r₃) : angleLt2' r₁ r₃ := by
  rw [angleLt2'_iff_not_angleLe2'] at h12 ⊢
  intro h31
  exact h12 (angleLe2_trans' h₂ h₃ h₁ h23 h31)

private lemma angleLt2_of_angleLe2_of_angleLt2' {r₁ r₂ r₃ : RowVec2}
    (h₁ : nonnegNonZero2 r₁) (h₂ : nonnegNonZero2 r₂) (h₃ : nonnegNonZero2 r₃)
    (h12 : angleLe2' r₁ r₂) (h23 : angleLt2' r₂ r₃) : angleLt2' r₁ r₃ := by
  rw [angleLt2'_iff_not_angleLe2'] at h23 ⊢
  intro h31
  exact h23 (angleLe2_trans' h₃ h₁ h₂ h31 h12)

private lemma mem_Q2_or_Q4_of_evalRow2_eq_zero' {r : RowVec2} (hr : nonnegNonZero2 r)
    {v : Fin 2 → ℝ} (hv : evalRow2 r v = 0) : inQ2 v ∨ inQ4 v := by
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr2 : (0 : ℝ) ≤ (r.2 : ℝ) := Rat.cast_nonneg.mpr hr.2.1
  have hv' : (r.1 : ℝ) * v 0 + (r.2 : ℝ) * v 1 = 0 := by simpa [evalRow2_apply] using hv
  rcases hr.pos_or_pos with h1 | h2
  · have h1' : (0 : ℝ) < (r.1 : ℝ) := Rat.cast_pos.mpr h1
    by_cases hv1 : 0 ≤ v 1
    · exact Or.inl ⟨by nlinarith, hv1⟩
    · push Not at hv1
      exact Or.inr ⟨by nlinarith, le_of_lt hv1⟩
  · have h2' : (0 : ℝ) < (r.2 : ℝ) := Rat.cast_pos.mpr h2
    by_cases hv0 : v 0 ≤ 0
    · exact Or.inl ⟨hv0, by nlinarith⟩
    · push Not at hv0
      exact Or.inr ⟨le_of_lt hv0, by nlinarith⟩

private lemma evalRow2_nonneg_of_angleLe2' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLe2' r r') {v : Fin 2 → ℝ} (hv : inQ2 v)
    (hnonneg : 0 ≤ evalRow2 r v) : 0 ≤ evalRow2 r' v := by
  have hangR : (r'.1 : ℝ) * (r.2 : ℝ) ≤ (r.1 : ℝ) * (r'.2 : ℝ) := by exact_mod_cast hang
  have hr'2 : (0 : ℝ) ≤ (r'.2 : ℝ) := Rat.cast_nonneg.mpr hr'.2.1
  rcases eq_or_lt_of_le hr.2.1 with h2zero | h2pos
  · have h1pos : (0 : ℝ) < (r.1 : ℝ) := by
      rcases hr.pos_or_pos with h1 | h2
      · exact Rat.cast_pos.mpr h1
      · linarith
    have hr2R : (r.2 : ℝ) = 0 := by exact_mod_cast h2zero.symm
    have hv0_ge : 0 ≤ v 0 := by
      have : 0 ≤ (r.1 : ℝ) * v 0 := by simpa [evalRow2_apply, hr2R] using hnonneg
      exact nonneg_of_mul_nonneg_right this h1pos
    have hv0_eq : v 0 = 0 := le_antisymm hv.1 hv0_ge
    simp only [evalRow2_apply, hv0_eq, mul_zero, zero_add]
    exact mul_nonneg hr'2 hv.2
  · have hr2pos : (0 : ℝ) < (r.2 : ℝ) := Rat.cast_pos.mpr h2pos
    refine nonneg_of_mul_nonneg_right ?_ hr2pos
    have hid :
        (r.2 : ℝ) * evalRow2 r' v =
          ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 +
            (r'.2 : ℝ) * evalRow2 r v := by
      simp only [evalRow2_apply]; ring
    rw [hid]
    have ht1 : 0 ≤ ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hangR) hv.1
    have ht2 : 0 ≤ (r'.2 : ℝ) * evalRow2 r v := mul_nonneg hr'2 hnonneg
    linarith

private lemma evalRow2_neg_of_angleLe2' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLe2' r r') {v : Fin 2 → ℝ} (hv : inQ2 v)
    (hneg : evalRow2 r' v < 0) : evalRow2 r v < 0 := by
  by_contra h
  push Not at h
  exact not_le_of_gt hneg (evalRow2_nonneg_of_angleLe2' hr hr' hang hv h)

private lemma evalRow2_nonpos_of_angleLe2' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLe2' r r') {v : Fin 2 → ℝ} (hv : inQ2 v)
    (hnonpos : evalRow2 r' v ≤ 0) : evalRow2 r v ≤ 0 := by
  have hangR : (r'.1 : ℝ) * (r.2 : ℝ) ≤ (r.1 : ℝ) * (r'.2 : ℝ) := by exact_mod_cast hang
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr2 : (0 : ℝ) ≤ (r.2 : ℝ) := Rat.cast_nonneg.mpr hr.2.1
  rcases eq_or_lt_of_le hr'.2.1 with h'2zero | h'2pos
  · have h'1pos : 0 < r'.1 := by
      rcases hr'.pos_or_pos with h1 | h2
      · exact h1
      · linarith
    have hr2_zero : r.2 = 0 := by
      have hmul : r'.1 * r.2 ≤ 0 := by
        have h : r'.1 * r.2 ≤ r.1 * r'.2 := hang
        rw [← h'2zero, mul_zero] at h
        exact h
      exact le_antisymm (nonpos_of_mul_nonpos_right hmul h'1pos) hr.2.1
    have hr2R : (r.2 : ℝ) = 0 := by exact_mod_cast hr2_zero
    simp only [evalRow2_apply, hr2R, zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hr1 hv.1
  · have hr'2pos : (0 : ℝ) < (r'.2 : ℝ) := Rat.cast_pos.mpr h'2pos
    refine nonpos_of_mul_nonpos_right ?_ hr'2pos
    have hid :
        (r'.2 : ℝ) * evalRow2 r v =
          ((r.1 : ℝ) * (r'.2 : ℝ) - (r'.1 : ℝ) * (r.2 : ℝ)) * v 0 +
            (r.2 : ℝ) * evalRow2 r' v := by
      simp only [evalRow2_apply]; ring
    rw [hid]
    have ht1 : ((r.1 : ℝ) * (r'.2 : ℝ) - (r'.1 : ℝ) * (r.2 : ℝ)) * v 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hangR) hv.1
    have ht2 : (r.2 : ℝ) * evalRow2 r' v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr2 hnonpos
    linarith

private lemma evalRow2_pos_of_angleLt2' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLt2' r r') {v : Fin 2 → ℝ} (hv : inQ2 v) (hvne : v ≠ 0)
    (hnonneg : 0 ≤ evalRow2 r v) : 0 < evalRow2 r' v := by
  have hangR : (r'.1 : ℝ) * (r.2 : ℝ) < (r.1 : ℝ) * (r'.2 : ℝ) := by exact_mod_cast hang
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr'1 : (0 : ℝ) ≤ (r'.1 : ℝ) := Rat.cast_nonneg.mpr hr'.1
  have hr'2 : (0 : ℝ) ≤ (r'.2 : ℝ) := Rat.cast_nonneg.mpr hr'.2.1
  have hprod_pos : (0 : ℝ) < (r.1 : ℝ) * (r'.2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (r'.1 : ℝ) * (r.2 : ℝ) :=
      mul_nonneg hr'1 (Rat.cast_nonneg.mpr hr.2.1)
    linarith
  have hr1pos : (0 : ℝ) < (r.1 : ℝ) := by
    by_contra h
    push Not at h
    have : (r.1 : ℝ) = 0 := le_antisymm h hr1
    simp [this] at hprod_pos
  have hr'2pos : (0 : ℝ) < (r'.2 : ℝ) := by
    by_contra h
    push Not at h
    have : (r'.2 : ℝ) = 0 := le_antisymm h hr'2
    simp [this] at hprod_pos
  by_cases hv0_lt : v 0 < 0
  · rcases eq_or_lt_of_le hr.2.1 with h2zero | h2pos
    · have hr2R : (r.2 : ℝ) = 0 := by exact_mod_cast h2zero.symm
      have : 0 ≤ (r.1 : ℝ) * v 0 := by simpa [evalRow2_apply, hr2R] using hnonneg
      linarith [mul_neg_of_pos_of_neg hr1pos hv0_lt]
    · have hr2pos : (0 : ℝ) < (r.2 : ℝ) := Rat.cast_pos.mpr h2pos
      refine pos_of_mul_pos_right ?_ (le_of_lt hr2pos)
      have hid :
          (r.2 : ℝ) * evalRow2 r' v =
            ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 +
              (r'.2 : ℝ) * evalRow2 r v := by
        simp only [evalRow2_apply]; ring
      rw [hid]
      have ht1 : 0 < ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hangR) hv0_lt
      have ht2 : 0 ≤ (r'.2 : ℝ) * evalRow2 r v := mul_nonneg hr'2 hnonneg
      linarith
  · have hv0_eq : v 0 = 0 := le_antisymm hv.1 (le_of_not_gt hv0_lt)
    have hv1_pos : 0 < v 1 := by
      rcases eq_or_lt_of_le hv.2 with h1zero | h1pos
      · exfalso
        apply hvne
        ext i
        fin_cases i
        · exact hv0_eq
        · exact h1zero.symm
      · exact h1pos
    simp only [evalRow2_apply, hv0_eq, mul_zero, zero_add]
    exact mul_pos hr'2pos hv1_pos

private lemma evalRow2_nonneg_of_angleLe2_Q4' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLe2' r r') {v : Fin 2 → ℝ} (hv : inQ4 v)
    (hnonneg : 0 ≤ evalRow2 r' v) : 0 ≤ evalRow2 r v := by
  rw [← evalRow2_swap']
  have hsw : 0 ≤ evalRow2 (swapRow2' r') (swap2 v) := by
    rw [evalRow2_swap']
    exact hnonneg
  exact evalRow2_nonneg_of_angleLe2' hr'.swap hr.swap
    ((angleLe2'_swap_iff r r').mpr hang) ((inQ2_swap2_iff' v).mpr hv) hsw

private lemma evalRow2_neg_of_angleLe2_Q4' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLe2' r r') {v : Fin 2 → ℝ} (hv : inQ4 v)
    (hneg : evalRow2 r v < 0) : evalRow2 r' v < 0 := by
  by_contra h
  push Not at h
  exact not_le_of_gt hneg (evalRow2_nonneg_of_angleLe2_Q4' hr hr' hang hv h)

private lemma evalRow2_pos_of_angleLt2_Q4' {r r' : RowVec2}
    (hr : nonnegNonZero2 r) (hr' : nonnegNonZero2 r')
    (hang : angleLt2' r r') {v : Fin 2 → ℝ} (hv : inQ4 v) (hvne : v ≠ 0)
    (hnonneg : 0 ≤ evalRow2 r' v) : 0 < evalRow2 r v := by
  rw [← evalRow2_swap']
  have hsw : 0 ≤ evalRow2 (swapRow2' r') (swap2 v) := by
    rw [evalRow2_swap']
    exact hnonneg
  exact evalRow2_pos_of_angleLt2' hr'.swap hr.swap
    ((angleLt2'_swap_iff r r').mpr hang) ((inQ2_swap2_iff' v).mpr hv)
    (mt (swap2_eq_zero_iff v).mp hvne) hsw

private lemma exists_max_angleLe2' {S : Finset RowVec2} (hS : S.Nonempty)
    (hnn : ∀ r ∈ S, nonnegNonZero2 r) :
    ∃ r_max ∈ S, ∀ r ∈ S, angleLe2' r r_max := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hmS, hm⟩ := ih hs (fun r hr ↦ hnn r (Finset.mem_insert_of_mem hr))
      rcases angleLe2'_total a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]; exact ham
        · exact hm r hrs
      · refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]; exact angleLe2'_refl a
        · exact angleLe2_trans' (hnn r hr) (hnn m (Finset.mem_insert_of_mem hmS))
            (hnn a (Finset.mem_insert_self a s)) (hm r hrs) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
      rw [hs] at hr
      rcases Finset.mem_insert.mp hr with hreq | hmem
      · rw [hreq]; exact angleLe2'_refl a
      · exact absurd hmem (Finset.notMem_empty r)

private lemma exists_min_angleLe2' {S : Finset RowVec2} (hS : S.Nonempty)
    (hnn : ∀ r ∈ S, nonnegNonZero2 r) :
    ∃ r_min ∈ S, ∀ r ∈ S, angleLe2' r_min r := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hmS, hm⟩ := ih hs (fun r hr ↦ hnn r (Finset.mem_insert_of_mem hr))
      rcases angleLe2'_total a m with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]; exact angleLe2'_refl a
        · exact angleLe2_trans' (hnn a (Finset.mem_insert_self a s))
            (hnn m (Finset.mem_insert_of_mem hmS)) (hnn r hr) ham (hm r hrs)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]; exact hma
        · exact hm r hrs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
      rw [hs] at hr
      rcases Finset.mem_insert.mp hr with hreq | hmem
      · rw [hreq]; exact angleLe2'_refl a
      · exact absurd hmem (Finset.notMem_empty r)

private def nonZeroRows1 (F : ProductFamily2) : Finset RowVec2 :=
  F.rows1.filter (fun r ↦ r ≠ (0, 0))

private def nonZeroRows2 (F : ProductFamily2) : Finset RowVec2 :=
  F.rows2.filter (fun r ↦ r ≠ (0, 0))

private def allNonZeroRows (F : ProductFamily2) : Finset RowVec2 :=
  nonZeroRows1 F ∪ nonZeroRows2 F

private lemma nonZeroRows1_nonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ nonZeroRows1 F) : nonnegNonZero2 r := by
  rw [nonZeroRows1, Finset.mem_filter] at hr
  exact nonnegNonZero2_of_substoch (F.rows1_substoch r hr.1) hr.2

private lemma nonZeroRows2_nonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ nonZeroRows2 F) : nonnegNonZero2 r := by
  rw [nonZeroRows2, Finset.mem_filter] at hr
  exact nonnegNonZero2_of_substoch (F.rows2_substoch r hr.1) hr.2

private lemma allNonZeroRows_nonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ allNonZeroRows F) : nonnegNonZero2 r := by
  rcases Finset.mem_union.mp hr with h1 | h2
  · exact nonZeroRows1_nonnegNonZero2 F h1
  · exact nonZeroRows2_nonnegNonZero2 F h2

private def isKernelLineDir (F : ProductFamily2) (r : RowVec2) : Prop :=
  r ≠ (0, 0) ∧
    ((r ∈ F.rows1 ∧ (0, 0) ∈ F.rows2) ∨
     ((0, 0) ∈ F.rows1 ∧ r ∈ F.rows2) ∨
     (r ∈ F.rows1 ∧ ∃ r₂ ∈ F.rows2, r₂ ≠ (0, 0) ∧ r.1 * r₂.2 = r₂.1 * r.2))

private instance instDecidableIsKernelLineDir' (F : ProductFamily2) (r : RowVec2) :
    Decidable (isKernelLineDir F r) :=
  inferInstanceAs (Decidable (r ≠ (0, 0) ∧
    ((r ∈ F.rows1 ∧ (0, 0) ∈ F.rows2) ∨
     ((0, 0) ∈ F.rows1 ∧ r ∈ F.rows2) ∨
     (r ∈ F.rows1 ∧ ∃ r₂ ∈ F.rows2, r₂ ≠ (0, 0) ∧ r.1 * r₂.2 = r₂.1 * r.2))))

private def kernelLineDirs (F : ProductFamily2) : Finset RowVec2 :=
  (allNonZeroRows F).filter (isKernelLineDir F)

private lemma mem_kernelLineDirs_iff' (F : ProductFamily2) (r : RowVec2) :
    r ∈ kernelLineDirs F ↔ isKernelLineDir F r := by
  rw [kernelLineDirs, Finset.mem_filter, allNonZeroRows,
    Finset.mem_union, nonZeroRows1, Finset.mem_filter,
    nonZeroRows2, Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h.2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨h1, h.1⟩
    · exact Or.inr ⟨h2, h.1⟩
    · exact Or.inl ⟨h1, h.1⟩

private lemma kernelLineDirs_nonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ kernelLineDirs F) : nonnegNonZero2 r := by
  rw [kernelLineDirs, Finset.mem_filter] at hr
  exact allNonZeroRows_nonnegNonZero2 F hr.1

private lemma exists_kernelLineDir_of_singular' (F : ProductFamily2)
    (hnotboth : ¬ ((0, 0) ∈ F.rows1 ∧ (0, 0) ∈ F.rows2))
    {r₁ r₂ : RowVec2} (hr₁ : r₁ ∈ F.rows1) (hr₂ : r₂ ∈ F.rows2)
    (hsing : r₁.1 * r₂.2 = r₂.1 * r₁.2) :
    ∃ r ∈ kernelLineDirs F, ∀ v : Fin 2 → ℝ,
      evalRow2 r₁ v = 0 → evalRow2 r₂ v = 0 → evalRow2 r v = 0 := by
  by_cases h1z : r₁ = (0, 0)
  · subst h1z
    have h2nz : r₂ ≠ (0, 0) := fun h2z ↦ hnotboth ⟨hr₁, h2z ▸ hr₂⟩
    refine ⟨r₂, (mem_kernelLineDirs_iff' F r₂).mpr ⟨h2nz, Or.inr (Or.inl ⟨hr₁, hr₂⟩)⟩, ?_⟩
    exact fun _ _ hv2 ↦ hv2
  · by_cases h2z : r₂ = (0, 0)
    · subst h2z
      refine ⟨r₁, (mem_kernelLineDirs_iff' F r₁).mpr ⟨h1z, Or.inl ⟨hr₁, hr₂⟩⟩, ?_⟩
      exact fun _ hv1 _ ↦ hv1
    · refine ⟨r₁, (mem_kernelLineDirs_iff' F r₁).mpr
        ⟨h1z, Or.inr (Or.inr ⟨hr₁, r₂, hr₂, h2z, hsing⟩)⟩, ?_⟩
      exact fun _ hv1 _ ↦ hv1

private lemma pfrMax2_nonneg_of_kernelLineDir_Q2' (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ kernelLineDirs F) {v : Fin 2 → ℝ} (hv : inQ2 v) (hnonneg : 0 ≤ evalRow2 r v) :
    0 ≤ pfrMax2 F v := by
  have hkd := (mem_kernelLineDirs_iff' F r).mp hr
  have hrnn := kernelLineDirs_nonnegNonZero2 F hr
  rcases hkd.2 with ⟨hr1, h02⟩ | ⟨h01, hr2⟩ | ⟨hr1, r₂, hr2, hr2nz, heq⟩
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h02
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h01
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)
  · have hr2nn : nonnegNonZero2 r₂ := nonnegNonZero2_of_substoch (F.rows2_substoch r₂ hr2) hr2nz
    have hang : angleLe2' r r₂ := le_of_eq heq.symm
    have h2nonneg : 0 ≤ evalRow2 r₂ v := evalRow2_nonneg_of_angleLe2' hrnn hr2nn hang hv hnonneg
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      exact h2nonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)

private lemma pfrMax2_nonneg_of_kernelLineDir_Q4' (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ kernelLineDirs F) {v : Fin 2 → ℝ} (hv : inQ4 v) (hnonneg : 0 ≤ evalRow2 r v) :
    0 ≤ pfrMax2 F v := by
  have hkd := (mem_kernelLineDirs_iff' F r).mp hr
  have hrnn := kernelLineDirs_nonnegNonZero2 F hr
  rcases hkd.2 with ⟨hr1, h02⟩ | ⟨h01, hr2⟩ | ⟨hr1, r₂, hr2, hr2nz, heq⟩
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h02
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h01
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)
  · have hr2nn : nonnegNonZero2 r₂ := nonnegNonZero2_of_substoch (F.rows2_substoch r₂ hr2) hr2nz
    have hang : angleLe2' r₂ r := le_of_eq heq
    have h2nonneg : 0 ≤ evalRow2 r₂ v :=
      evalRow2_nonneg_of_angleLe2_Q4' hr2nn hrnn hang hv hnonneg
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      exact h2nonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)

private lemma pfrMax2_nonpos_of_allNonZeroRows_neg' (F : ProductFamily2) {v : Fin 2 → ℝ}
    (hall : ∀ γ ∈ allNonZeroRows F, evalRow2 γ v < 0) : pfrMax2 F v ≤ 0 := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
    refine Finset.sup'_le F.rows1_nonempty _ fun r hr ↦ ?_
    by_cases hrz : r = (0, 0)
    · subst hrz; simp
    · have hmem : r ∈ allNonZeroRows F :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hrz⟩)
      exact le_of_lt (hall r hmem)
  · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
    refine Finset.sup'_le F.rows2_nonempty _ fun r hr ↦ ?_
    by_cases hrz : r = (0, 0)
    · subst hrz; simp
    · have hmem : r ∈ allNonZeroRows F :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hrz⟩)
      exact le_of_lt (hall r hmem)

/-! ### Main Dichotomy Lemma for `F_max` and `F_min` in Dimension Two -/

/-- Core `Q₂` case of `pfrMax2_eventually_comparable_or_never_zero`: when `ε 0 < 0` and `0 < ε 1`,
either `((pfrMax2 F)^[n]) ε ≠ 0` for all `n : ℕ`, or `VecComparable 0 (((pfrMax2 F)^[2]) ε)`. -/
private lemma pfrMax2_dichotomy_Q2 (F : ProductFamily2) {ε : Fin 2 → ℝ}
    (hε0 : ε 0 < 0) (hε1 : 0 < ε 1) :
    (∀ n : ℕ, ((pfrMax2 F)^[n]) ε ≠ 0) ∨ VecComparable 0 (((pfrMax2 F)^[2]) ε) := by
  have hεQ2 : inQ2 ε := ⟨le_of_lt hε0, le_of_lt hε1⟩
  have hεne : ε ≠ 0 := fun h ↦ by simp [h] at hε0
  -- Special case: both states possess a zero action.
  by_cases hboth0 : (0, 0) ∈ F.rows1 ∧ (0, 0) ∈ F.rows2
  · right
    rw [vecComparable_iff]
    left
    have h1 : 0 ≤ pfrMax2 F ε := by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
        rw [← evalRow2_zero_row ε]
        exact Finset.le_sup' (fun r ↦ evalRow2 r ε) hboth0.1
      · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
        rw [← evalRow2_zero_row ε]
        exact Finset.le_sup' (fun r ↦ evalRow2 r ε) hboth0.2
    have h2 : pfrMax2 F 0 ≤ pfrMax2 F (pfrMax2 F ε) := pfrMax2_mono F h1
    rw [pfrMax2_zero] at h2
    exact h2
  -- Special case: no singular matrix exists in the product family.
  by_cases hkerEmpty : (kernelLineDirs F).Nonempty
  swap
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hkerEmpty
    have hker0 : ∀ v : Fin 2 → ℝ, pfrMax2 F v = 0 → v = 0 := by
      intro v hv
      obtain ⟨r₁, hr₁, r₂, hr₂, hv1, hv2⟩ := pfrMax2_eq_zero_imp_exists_ker F hv
      by_cases hdet : r₁.1 * r₂.2 = r₂.1 * r₁.2
      · obtain ⟨r, hrk, _⟩ := exists_kernelLineDir_of_singular' F hboth0 hr₁ hr₂ hdet
        simp [hkerEmpty] at hrk
      · exact eq_zero_of_det_ne_zero hdet hv1 hv2
    intro n
    induction n with
    | zero => exact hεne
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun h ↦ ih (hker0 _ h)
  -- General case: at least one kernel line exists. Pick `r_lo` of maximal angle.
  obtain ⟨r_lo, hrlo_mem, hrlo_max⟩ :=
    exists_max_angleLe2' hkerEmpty (fun r hr ↦ kernelLineDirs_nonnegNonZero2 F hr)
  have hrlo_nn : nonnegNonZero2 r_lo := kernelLineDirs_nonnegNonZero2 F hrlo_mem
  by_cases hcase1 : ∀ γ ∈ allNonZeroRows F, angleLe2' γ r_lo
  · -- Case 1: `r_lo` has maximal angle among all non-zero actions.
    right
    rw [vecComparable_iff]
    have hstep1 : 0 ≤ pfrMax2 F ε ∨ pfrMax2 F ε ≤ 0 := by
      by_cases hrlo_sign : 0 ≤ evalRow2 r_lo ε
      · exact Or.inl (pfrMax2_nonneg_of_kernelLineDir_Q2' F hrlo_mem hεQ2 hrlo_sign)
      · push Not at hrlo_sign
        refine Or.inr (pfrMax2_nonpos_of_allNonZeroRows_neg' F fun γ hγ ↦ ?_)
        exact evalRow2_neg_of_angleLe2' (allNonZeroRows_nonnegNonZero2 F hγ) hrlo_nn
          (hcase1 γ hγ) hεQ2 hrlo_sign
    rcases hstep1 with h0le | hle0
    · left
      have h2 : pfrMax2 F 0 ≤ pfrMax2 F (pfrMax2 F ε) := pfrMax2_mono F h0le
      rw [pfrMax2_zero] at h2
      exact h2
    · right
      have h2 : pfrMax2 F (pfrMax2 F ε) ≤ pfrMax2 F 0 := pfrMax2_mono F hle0
      rw [pfrMax2_zero] at h2
      exact h2
  · -- Case 2: some non-zero action `γ` has strictly larger angle than `r_lo`.
    push Not at hcase1
    obtain ⟨γ, hγ_mem, hγ_gt⟩ := hcase1
    rw [← angleLt2'_iff_not_angleLe2'] at hγ_gt
    have hγ_nn : nonnegNonZero2 γ := allNonZeroRows_nonnegNonZero2 F hγ_mem
    -- Step 2.1: `F⁻¹(0) ∩ Q₂ = {0}`.
    have hkerQ2 : ∀ v : Fin 2 → ℝ, inQ2 v → pfrMax2 F v = 0 → v = 0 := by
      intro v hvQ2 hv0
      by_contra hvne
      obtain ⟨r₁, hr₁, r₂, hr₂, hv1, hv2⟩ := pfrMax2_eq_zero_imp_exists_ker F hv0
      by_cases hdet : r₁.1 * r₂.2 = r₂.1 * r₁.2
      · obtain ⟨rk, hrk_mem, hrk_eval⟩ := exists_kernelLineDir_of_singular' F hboth0 hr₁ hr₂ hdet
        have hrk_nn := kernelLineDirs_nonnegNonZero2 F hrk_mem
        have hang_k_γ : angleLt2' rk γ :=
          angleLt2_of_angleLe2_of_angleLt2' hrk_nn hrlo_nn hγ_nn (hrlo_max rk hrk_mem) hγ_gt
        have hγ_pos : 0 < evalRow2 γ v :=
          evalRow2_pos_of_angleLt2' hrk_nn hγ_nn hang_k_γ hvQ2 hvne
            (le_of_eq (hrk_eval v hv1 hv2).symm)
        rcases Finset.mem_union.mp hγ_mem with hγ1 | hγ2
        · have h1 := (Finset.mem_filter.mp hγ1).1
          have hle := Finset.le_sup' (fun r ↦ evalRow2 r v) h1
          have hsup0 : F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r v) = 0 := by
            simpa [pfrMax2_apply_zero] using congrFun hv0 0
          linarith
        · have h2 := (Finset.mem_filter.mp hγ2).1
          have hle := Finset.le_sup' (fun r ↦ evalRow2 r v) h2
          have hsup0 : F.rows2.sup' F.rows2_nonempty (fun r ↦ evalRow2 r v) = 0 := by
            simpa [pfrMax2_apply_one] using congrFun hv0 1
          linarith
      · exact hvne (eq_zero_of_det_ne_zero hdet hv1 hv2)
    -- Step 2.2: Both `nonZeroRows1` and `nonZeroRows2` are nonempty.
    have hnz1 : (nonZeroRows1 F).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h01 : (0, 0) ∈ F.rows1 := by
        obtain ⟨r, hr⟩ := F.rows1_nonempty
        by_cases hrz : r = (0, 0)
        · exact hrz ▸ hr
        · exfalso
          have : r ∈ nonZeroRows1 F := Finset.mem_filter.mpr ⟨hr, hrz⟩
          simp [h] at this
      have hγ2 : γ ∈ nonZeroRows2 F := by
        rcases Finset.mem_union.mp hγ_mem with h1 | h2
        · simp [h] at h1
        · exact h2
      have hγ_kd : γ ∈ kernelLineDirs F :=
        (mem_kernelLineDirs_iff' F γ).mpr
          ⟨(Finset.mem_filter.mp hγ2).2, Or.inr (Or.inl ⟨h01, (Finset.mem_filter.mp hγ2).1⟩)⟩
      exact (hrlo_max γ hγ_kd).not_angleLt2' hγ_gt
    have hnz2 : (nonZeroRows2 F).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h02 : (0, 0) ∈ F.rows2 := by
        obtain ⟨r, hr⟩ := F.rows2_nonempty
        by_cases hrz : r = (0, 0)
        · exact hrz ▸ hr
        · exfalso
          have : r ∈ nonZeroRows2 F := Finset.mem_filter.mpr ⟨hr, hrz⟩
          simp [h] at this
      have hγ1 : γ ∈ nonZeroRows1 F := by
        rcases Finset.mem_union.mp hγ_mem with h1 | h2
        · exact h1
        · simp [h] at h2
      have hγ_kd : γ ∈ kernelLineDirs F :=
        (mem_kernelLineDirs_iff' F γ).mpr
          ⟨(Finset.mem_filter.mp hγ1).2, Or.inl ⟨(Finset.mem_filter.mp hγ1).1, h02⟩⟩
      exact (hrlo_max γ hγ_kd).not_angleLt2' hγ_gt
    obtain ⟨α_lo, hαlo_mem, hαlo_max⟩ :=
      exists_max_angleLe2' hnz1 (fun r hr ↦ nonZeroRows1_nonnegNonZero2 F hr)
    obtain ⟨β_lo, hβlo_mem, hβlo_max⟩ :=
      exists_max_angleLe2' hnz2 (fun r hr ↦ nonZeroRows2_nonnegNonZero2 F hr)
    have hαlo_nn := nonZeroRows1_nonnegNonZero2 F hαlo_mem
    have hβlo_nn := nonZeroRows2_nonnegNonZero2 F hβlo_mem
    have hαlo_r1 : α_lo ∈ F.rows1 := (Finset.mem_filter.mp hαlo_mem).1
    have hβlo_r2 : β_lo ∈ F.rows2 := (Finset.mem_filter.mp hβlo_mem).1
    -- `α_lo` and `β_lo` cannot share the same angle.
    have hαβ_ne : ¬ (angleLe2' α_lo β_lo ∧ angleLe2' β_lo α_lo) := by
      rintro ⟨h12, h21⟩
      have heq : α_lo.1 * β_lo.2 = β_lo.1 * α_lo.2 := le_antisymm h21 h12
      have hα_kd : α_lo ∈ kernelLineDirs F :=
        (mem_kernelLineDirs_iff' F α_lo).mpr
          ⟨hαlo_nn.2.2, Or.inr (Or.inr ⟨hαlo_r1, β_lo, hβlo_r2, hβlo_nn.2.2, heq⟩)⟩
      have hγ_le_rlo : angleLe2' γ r_lo := by
        rcases Finset.mem_union.mp hγ_mem with hγ1 | hγ2
        · exact angleLe2_trans' hγ_nn hαlo_nn hrlo_nn (hαlo_max γ hγ1) (hrlo_max α_lo hα_kd)
        · exact angleLe2_trans' hγ_nn hαlo_nn hrlo_nn
            (angleLe2_trans' hγ_nn hβlo_nn hαlo_nn (hβlo_max γ hγ2) h21) (hrlo_max α_lo hα_kd)
      exact hγ_le_rlo.not_angleLt2' hγ_gt
    rcases angleLe2'_total α_lo β_lo with hα_le_β | hβ_le_α
    · -- Subcase 2(a): `angleLt2' α_lo β_lo`.
      have hα_lt_β : angleLt2' α_lo β_lo :=
        (angleLt2'_iff_not_angleLe2' α_lo β_lo).mpr fun h ↦ hαβ_ne ⟨hα_le_β, h⟩
      have hno0_1 : (0, 0) ∉ F.rows1 := by
        intro h01
        have hβ_kd : β_lo ∈ kernelLineDirs F :=
          (mem_kernelLineDirs_iff' F β_lo).mpr ⟨hβlo_nn.2.2, Or.inr (Or.inl ⟨h01, hβlo_r2⟩)⟩
        have hγ_le_rlo : angleLe2' γ r_lo := by
          rcases Finset.mem_union.mp hγ_mem with hγ1 | hγ2
          · exact angleLe2_trans' hγ_nn hβlo_nn hrlo_nn
              (angleLt2_of_angleLe2_of_angleLt2'
                hγ_nn hαlo_nn hβlo_nn (hαlo_max γ hγ1) hα_lt_β).angleLe2'
              (hrlo_max β_lo hβ_kd)
          · exact angleLe2_trans' hγ_nn hβlo_nn hrlo_nn (hβlo_max γ hγ2) (hrlo_max β_lo hβ_kd)
        exact hγ_le_rlo.not_angleLt2' hγ_gt
      have hnotQ4 : ∀ n : ℕ, ¬ inQ4 (((pfrMax2 F)^[n]) ε) := by
        intro n
        induction n with
        | zero =>
          simp only [Function.iterate_zero, id_eq, inQ4]
          rintro ⟨hy0, _⟩
          linarith
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          set y := ((pfrMax2 F)^[n]) ε
          rintro ⟨hy0, hy1⟩
          have hy0' : 0 ≤ F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r y) := by
            simpa [pfrMax2_apply_zero] using hy0
          have hy1' : F.rows2.sup' F.rows2_nonempty (fun r ↦ evalRow2 r y) ≤ 0 := by
            simpa [pfrMax2_apply_one] using hy1
          obtain ⟨r₁, hr₁, hr₁_eq⟩ :=
            Finset.exists_mem_eq_sup' F.rows1_nonempty (fun r ↦ evalRow2 r y)
          have hr₁_nonneg : 0 ≤ evalRow2 r₁ y := hr₁_eq ▸ hy0'
          have hr₁_nz : r₁ ∈ nonZeroRows1 F :=
            Finset.mem_filter.mpr ⟨hr₁, fun h ↦ hno0_1 (h ▸ hr₁)⟩
          have hr₁_nn := nonZeroRows1_nonnegNonZero2 F hr₁_nz
          have hβ_le0 : evalRow2 β_lo y ≤ 0 :=
            (Finset.le_sup' (fun r ↦ evalRow2 r y) hβlo_r2).trans hy1'
          by_cases hy_x : y 0 < 0
          · by_cases hy_y : 0 ≤ y 1
            · have hyQ2 : inQ2 y := ⟨le_of_lt hy_x, hy_y⟩
              have hyne : y ≠ 0 := fun h ↦ by simp [h] at hy_x
              have hα_nonneg : 0 ≤ evalRow2 α_lo y :=
                evalRow2_nonneg_of_angleLe2' hr₁_nn hαlo_nn (hαlo_max r₁ hr₁_nz) hyQ2 hr₁_nonneg
              have hβ_pos : 0 < evalRow2 β_lo y :=
                evalRow2_pos_of_angleLt2' hαlo_nn hβlo_nn hα_lt_β hyQ2 hyne hα_nonneg
              linarith
            · push Not at hy_y
              have hr₁_1 : (0 : ℝ) ≤ (r₁.1 : ℝ) := Rat.cast_nonneg.mpr hr₁_nn.1
              have hr₁_2 : (0 : ℝ) ≤ (r₁.2 : ℝ) := Rat.cast_nonneg.mpr hr₁_nn.2.1
              rcases hr₁_nn.pos_or_pos with h1p | h2p
              · have : (0 : ℝ) < (r₁.1 : ℝ) := Rat.cast_pos.mpr h1p
                nlinarith [show evalRow2 r₁ y = (r₁.1 : ℝ) * y 0 + (r₁.2 : ℝ) * y 1 from
                  evalRow2_apply r₁ y]
              · have : (0 : ℝ) < (r₁.2 : ℝ) := Rat.cast_pos.mpr h2p
                nlinarith [show evalRow2 r₁ y = (r₁.1 : ℝ) * y 0 + (r₁.2 : ℝ) * y 1 from
                  evalRow2_apply r₁ y]
          · push Not at hy_x
            have hy_y : 0 < y 1 := by
              by_contra h
              push Not at h
              exact ih ⟨hy_x, h⟩
            have hβ_1 : (0 : ℝ) ≤ (β_lo.1 : ℝ) := Rat.cast_nonneg.mpr hβlo_nn.1
            have hβ_2 : (0 : ℝ) ≤ (β_lo.2 : ℝ) := Rat.cast_nonneg.mpr hβlo_nn.2.1
            rcases hβlo_nn.pos_or_pos with h1p | h2p
            · have : (0 : ℝ) < (β_lo.1 : ℝ) := Rat.cast_pos.mpr h1p
              by_cases hy0_pos : 0 < y 0
              · nlinarith [show evalRow2 β_lo y =
                  (β_lo.1 : ℝ) * y 0 + (β_lo.2 : ℝ) * y 1 from evalRow2_apply β_lo y]
              · have hy0_eq : y 0 = 0 := le_antisymm (le_of_not_gt hy0_pos) hy_x
                have hyQ2 : inQ2 y := ⟨le_of_eq hy0_eq, le_of_lt hy_y⟩
                have hyne : y ≠ 0 := fun h ↦ by simp [h] at hy_y
                have hα_nonneg : 0 ≤ evalRow2 α_lo y :=
                  evalRow2_nonneg_of_angleLe2' hr₁_nn hαlo_nn (hαlo_max r₁ hr₁_nz) hyQ2 hr₁_nonneg
                have hβ_pos : 0 < evalRow2 β_lo y :=
                  evalRow2_pos_of_angleLt2' hαlo_nn hβlo_nn hα_lt_β hyQ2 hyne hα_nonneg
                linarith
            · have : (0 : ℝ) < (β_lo.2 : ℝ) := Rat.cast_pos.mpr h2p
              nlinarith [show evalRow2 β_lo y =
                (β_lo.1 : ℝ) * y 0 + (β_lo.2 : ℝ) * y 1 from evalRow2_apply β_lo y]
      left
      intro n hzero
      apply hnotQ4 n
      rw [hzero]
      exact ⟨le_rfl, le_rfl⟩
    · -- Subcase 2(b): `angleLt2' β_lo α_lo`.
      have hβ_lt_α : angleLt2' β_lo α_lo :=
        (angleLt2'_iff_not_angleLe2' β_lo α_lo).mpr fun h ↦ hαβ_ne ⟨h, hβ_le_α⟩
      have hno0_2 : (0, 0) ∉ F.rows2 := by
        intro h02
        have hα_kd : α_lo ∈ kernelLineDirs F :=
          (mem_kernelLineDirs_iff' F α_lo).mpr ⟨hαlo_nn.2.2, Or.inl ⟨hαlo_r1, h02⟩⟩
        have hγ_le_rlo : angleLe2' γ r_lo := by
          rcases Finset.mem_union.mp hγ_mem with hγ1 | hγ2
          · exact angleLe2_trans' hγ_nn hαlo_nn hrlo_nn (hαlo_max γ hγ1) (hrlo_max α_lo hα_kd)
          · exact angleLe2_trans' hγ_nn hαlo_nn hrlo_nn
              ((angleLt2_of_angleLe2_of_angleLt2'
                hγ_nn hβlo_nn hαlo_nn (hβlo_max γ hγ2) hβ_lt_α).angleLe2')
              (hrlo_max α_lo hα_kd)
        exact hγ_le_rlo.not_angleLt2' hγ_gt
      by_cases hα_sign : evalRow2 α_lo ε ≤ 0
      · right
        rw [vecComparable_iff]
        right
        have h1 : pfrMax2 F ε ≤ 0 := by
          intro i
          fin_cases i
          · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
            refine Finset.sup'_le F.rows1_nonempty _ fun r hr ↦ ?_
            by_cases hrz : r = (0, 0)
            · subst hrz; simp
            · have hr_nz : r ∈ nonZeroRows1 F := Finset.mem_filter.mpr ⟨hr, hrz⟩
              exact evalRow2_nonpos_of_angleLe2' (nonZeroRows1_nonnegNonZero2 F hr_nz)
                hαlo_nn (hαlo_max r hr_nz) hεQ2 hα_sign
          · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
            refine Finset.sup'_le F.rows2_nonempty _ fun r hr ↦ ?_
            have hr_nz : r ∈ nonZeroRows2 F :=
              Finset.mem_filter.mpr ⟨hr, fun h ↦ hno0_2 (h ▸ hr)⟩
            have hr_le_α : angleLe2' r α_lo :=
              angleLe2_trans' (nonZeroRows2_nonnegNonZero2 F hr_nz) hβlo_nn hαlo_nn
                (hβlo_max r hr_nz) hβ_lt_α.angleLe2'
            exact evalRow2_nonpos_of_angleLe2' (nonZeroRows2_nonnegNonZero2 F hr_nz)
              hαlo_nn hr_le_α hεQ2 hα_sign
        have h2 : pfrMax2 F (pfrMax2 F ε) ≤ pfrMax2 F 0 := pfrMax2_mono F h1
        rw [pfrMax2_zero] at h2
        exact h2
      · push Not at hα_sign
        by_cases hβ_sign : 0 ≤ evalRow2 β_lo ε
        · right
          rw [vecComparable_iff]
          left
          have h1 : 0 ≤ pfrMax2 F ε := by
            intro i
            fin_cases i
            · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
              exact (le_of_lt hα_sign).trans (Finset.le_sup' (fun r ↦ evalRow2 r ε) hαlo_r1)
            · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
              exact hβ_sign.trans (Finset.le_sup' (fun r ↦ evalRow2 r ε) hβlo_r2)
          have h2 : pfrMax2 F 0 ≤ pfrMax2 F (pfrMax2 F ε) := pfrMax2_mono F h1
          rw [pfrMax2_zero] at h2
          exact h2
        · -- `evalRow2 β_lo ε < 0 < evalRow2 α_lo ε`, so `w := pfrMax2 F ε ∈ Q₄ \ {0}`.
          push Not at hβ_sign
          set w := pfrMax2 F ε
          have hw0 : 0 < w 0 := by
            have hw0' : F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r ε) = w 0 :=
              (pfrMax2_apply_zero F ε).symm
            rw [← hw0']
            exact lt_of_lt_of_le hα_sign (Finset.le_sup' (fun r ↦ evalRow2 r ε) hαlo_r1)
          have hw1 : w 1 < 0 := by
            simp only [w, pfrMax2_apply_one, Finset.sup'_lt_iff]
            intro r hr
            have hr_nz : r ∈ nonZeroRows2 F :=
              Finset.mem_filter.mpr ⟨hr, fun h ↦ hno0_2 (h ▸ hr)⟩
            exact evalRow2_neg_of_angleLe2' (nonZeroRows2_nonnegNonZero2 F hr_nz)
              hβlo_nn (hβlo_max r hr_nz) hεQ2 hβ_sign
          have hwQ4 : inQ4 w := ⟨le_of_lt hw0, le_of_lt hw1⟩
          have hwne : w ≠ 0 := fun h ↦ by simp [h] at hw0
          -- Analyze `w ∈ Q₄ \ {0}` using `r_hi` of minimal angle among `kernelLineDirs`.
          obtain ⟨r_hi, hrhi_mem, hrhi_min⟩ :=
            exists_min_angleLe2' hkerEmpty (fun r hr ↦ kernelLineDirs_nonnegNonZero2 F hr)
          have hrhi_nn := kernelLineDirs_nonnegNonZero2 F hrhi_mem
          by_cases hcase_hi : ∀ γ' ∈ allNonZeroRows F, angleLe2' r_hi γ'
          · right
            rw [vecComparable_iff]
            have hstep2 : 0 ≤ pfrMax2 F w ∨ pfrMax2 F w ≤ 0 := by
              by_cases hrhi_sign : 0 ≤ evalRow2 r_hi w
              · exact Or.inl (pfrMax2_nonneg_of_kernelLineDir_Q4' F hrhi_mem hwQ4 hrhi_sign)
              · push Not at hrhi_sign
                refine Or.inr (pfrMax2_nonpos_of_allNonZeroRows_neg' F fun γ' hγ' ↦ ?_)
                exact evalRow2_neg_of_angleLe2_Q4' hrhi_nn
                  (allNonZeroRows_nonnegNonZero2 F hγ') (hcase_hi γ' hγ') hwQ4 hrhi_sign
            have hiter2 : ((pfrMax2 F)^[2]) ε = pfrMax2 F w := by
              rw [Function.iterate_succ_apply', Function.iterate_one]
            rw [hiter2]
            exact hstep2
          · push Not at hcase_hi
            obtain ⟨γ', hγ'_mem, hγ'_lt⟩ := hcase_hi
            rw [← angleLt2'_iff_not_angleLe2'] at hγ'_lt
            have hγ'_nn := allNonZeroRows_nonnegNonZero2 F hγ'_mem
            have hkerQ4 : ∀ v : Fin 2 → ℝ, inQ4 v → pfrMax2 F v = 0 → v = 0 := by
              intro v hvQ4 hv0
              by_contra hvne
              obtain ⟨r₁, hr₁, r₂, hr₂, hv1, hv2⟩ := pfrMax2_eq_zero_imp_exists_ker F hv0
              by_cases hdet : r₁.1 * r₂.2 = r₂.1 * r₁.2
              · obtain ⟨rk, hrk_mem, hrk_eval⟩ :=
                  exists_kernelLineDir_of_singular' F hboth0 hr₁ hr₂ hdet
                have hrk_nn := kernelLineDirs_nonnegNonZero2 F hrk_mem
                have hang_γ'_k : angleLt2' γ' rk :=
                  angleLt2_of_angleLt2_of_angleLe2'
                    hγ'_nn hrhi_nn hrk_nn hγ'_lt (hrhi_min rk hrk_mem)
                have hγ'_pos : 0 < evalRow2 γ' v :=
                  evalRow2_pos_of_angleLt2_Q4' hγ'_nn hrk_nn hang_γ'_k hvQ4 hvne
                    (le_of_eq (hrk_eval v hv1 hv2).symm)
                rcases Finset.mem_union.mp hγ'_mem with hγ1 | hγ2
                · have h1 := (Finset.mem_filter.mp hγ1).1
                  have hle := Finset.le_sup' (fun r ↦ evalRow2 r v) h1
                  have hsup0 : F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r v) = 0 := by
                    simpa [pfrMax2_apply_zero] using congrFun hv0 0
                  linarith
                · have h2 := (Finset.mem_filter.mp hγ2).1
                  have hle := Finset.le_sup' (fun r ↦ evalRow2 r v) h2
                  have hsup0 : F.rows2.sup' F.rows2_nonempty (fun r ↦ evalRow2 r v) = 0 := by
                    simpa [pfrMax2_apply_one] using congrFun hv0 1
                  linarith
              · exact hvne (eq_zero_of_det_ne_zero hdet hv1 hv2)
            have hkerAll : ∀ v : Fin 2 → ℝ, pfrMax2 F v = 0 → v = 0 := by
              intro v hv0
              obtain ⟨r₁, hr₁, r₂, hr₂, hv1, hv2⟩ := pfrMax2_eq_zero_imp_exists_ker F hv0
              have hquad : inQ2 v ∨ inQ4 v := by
                by_cases h1z : r₁ = (0, 0)
                · have h2nz : r₂ ≠ (0, 0) := fun h2z ↦ hboth0 ⟨h1z ▸ hr₁, h2z ▸ hr₂⟩
                  exact mem_Q2_or_Q4_of_evalRow2_eq_zero'
                    (nonnegNonZero2_of_substoch (F.rows2_substoch r₂ hr₂) h2nz) hv2
                · exact mem_Q2_or_Q4_of_evalRow2_eq_zero'
                    (nonnegNonZero2_of_substoch (F.rows1_substoch r₁ hr₁) h1z) hv1
              rcases hquad with hq2 | hq4
              · exact hkerQ2 v hq2 hv0
              · exact hkerQ4 v hq4 hv0
            left
            intro n
            induction n with
            | zero => exact hεne
            | succ n ih =>
              rw [Function.iterate_succ_apply']
              exact fun h ↦ ih (hkerAll _ h)

/-- Swap the two states and row coordinates of a `ProductFamily2`. -/
private def swapFamily2 (F : ProductFamily2) : ProductFamily2 where
  rows1 := F.rows2.image swapRow2
  rows2 := F.rows1.image swapRow2
  rows1_nonempty := F.rows2_nonempty.image swapRow2
  rows2_nonempty := F.rows1_nonempty.image swapRow2
  rows1_substoch := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    exact (F.rows2_substoch r' hr').swap
  rows2_substoch := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    exact (F.rows1_substoch r' hr').swap

private lemma pfrMax2_swapFamily2 (F : ProductFamily2) (v : Fin 2 → ℝ) :
    pfrMax2 (swapFamily2 F) (swap2 v) = swap2 (pfrMax2 F v) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pfrMax2_apply_zero, swapFamily2, swap2_apply_zero, pfrMax2_apply_one]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (F.rows2_nonempty.image swapRow2) _ fun r hr ↦ ?_
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
      rw [evalRow2_swap]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) hr'
    · refine Finset.sup'_le F.rows2_nonempty _ fun r' hr' ↦ ?_
      rw [← evalRow2_swap r' v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s (swap2 v))
        (Finset.mem_image.mpr ⟨r', hr', rfl⟩)
  · simp only [Fin.mk_one, pfrMax2_apply_one, swapFamily2, swap2_apply_one, pfrMax2_apply_zero]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (F.rows1_nonempty.image swapRow2) _ fun r hr ↦ ?_
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
      rw [evalRow2_swap]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) hr'
    · refine Finset.sup'_le F.rows1_nonempty _ fun r' hr' ↦ ?_
      rw [← evalRow2_swap r' v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s (swap2 v))
        (Finset.mem_image.mpr ⟨r', hr', rfl⟩)

private lemma iterate_pfrMax2_swapFamily2 (F : ProductFamily2) (n : ℕ) (v : Fin 2 → ℝ) :
    ((pfrMax2 (swapFamily2 F))^[n]) (swap2 v) = swap2 (((pfrMax2 F)^[n]) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pfrMax2_swapFamily2, ih]

private lemma vecComparable_zero_swap2_iff (v : Fin 2 → ℝ) :
    VecComparable 0 (swap2 v) ↔ VecComparable 0 v := by
  rw [vecComparable_iff, vecComparable_iff]
  constructor
  · rintro (h | h)
    · left; intro i; fin_cases i
      · simpa [swap2_apply_one] using h 1
      · simpa [swap2_apply_zero] using h 0
    · right; intro i; fin_cases i
      · simpa [swap2_apply_one] using h 1
      · simpa [swap2_apply_zero] using h 0
  · rintro (h | h)
    · left; intro i; fin_cases i
      · simpa [swap2_apply_zero] using h 1
      · simpa [swap2_apply_one] using h 0
    · right; intro i; fin_cases i
      · simpa [swap2_apply_zero] using h 1
      · simpa [swap2_apply_one] using h 0

/-- For any two-dimensional substochastic product family `F` and initial vector `ε : Fin 2 → ℝ`,
either `((pfrMax2 F)^[n]) ε ≠ 0` for all `n : ℕ`, or `VecComparable 0 (((pfrMax2 F)^[2]) ε)`. -/
theorem pfrMax2_eventually_comparable_or_never_zero (F : ProductFamily2) (ε : Fin 2 → ℝ) :
    (∀ n : ℕ, ((pfrMax2 F)^[n]) ε ≠ 0) ∨ VecComparable 0 (((pfrMax2 F)^[2]) ε) := by
  by_cases hcomp : VecComparable 0 ε
  · right
    rw [vecComparable_iff] at hcomp ⊢
    rcases hcomp with h0le | hle0
    · left
      have h1 : pfrMax2 F 0 ≤ pfrMax2 F ε := pfrMax2_mono F h0le
      rw [pfrMax2_zero] at h1
      have h2 : pfrMax2 F 0 ≤ pfrMax2 F (pfrMax2 F ε) := pfrMax2_mono F h1
      rw [pfrMax2_zero] at h2
      exact h2
    · right
      have h1 : pfrMax2 F ε ≤ pfrMax2 F 0 := pfrMax2_mono F hle0
      rw [pfrMax2_zero] at h1
      have h2 : pfrMax2 F (pfrMax2 F ε) ≤ pfrMax2 F 0 := pfrMax2_mono F h1
      rw [pfrMax2_zero] at h2
      exact h2
  · rw [vecComparable_iff] at hcomp
    simp only [Pi.le_def, Pi.zero_apply, not_or, not_forall, not_le] at hcomp
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcomp
    fin_cases i <;> fin_cases j
    · linarith
    · exact pfrMax2_dichotomy_Q2 F hi hj
    · have hj' : swap2 ε 0 < 0 := by simpa [swap2_apply_zero] using hi
      have hi' : 0 < swap2 ε 1 := by simpa [swap2_apply_one] using hj
      have hswap :
          (∀ n : ℕ, ((pfrMax2 (swapFamily2 F))^[n]) (swap2 ε) ≠ 0) ∨
            VecComparable 0 (((pfrMax2 (swapFamily2 F))^[2]) (swap2 ε)) :=
        pfrMax2_dichotomy_Q2 (swapFamily2 F) hj' hi'
      rcases hswap with hnever | h2
      · left
        intro n hn
        apply hnever n
        rw [iterate_pfrMax2_swapFamily2, hn, swap2_eq_zero_iff]
      · right
        rw [iterate_pfrMax2_swapFamily2, vecComparable_zero_swap2_iff] at h2
        exact h2
    · linarith

/-- Dual dichotomy for `pfrMin2`: for any two-dimensional substochastic product family `F` and
initial vector `ε : Fin 2 → ℝ`, either `((pfrMin2 F)^[n]) ε ≠ 0` for all `n : ℕ`, or
`VecComparable 0 (((pfrMin2 F)^[2]) ε)`. -/
theorem pfrMin2_eventually_comparable_or_never_zero (F : ProductFamily2) (ε : Fin 2 → ℝ) :
    (∀ n : ℕ, ((pfrMin2 F)^[n]) ε ≠ 0) ∨ VecComparable 0 (((pfrMin2 F)^[2]) ε) := by
  rcases pfrMax2_eventually_comparable_or_never_zero F (-ε) with hnever | hcomp
  · left
    intro n hn
    apply hnever n
    rw [iterate_pfrMin2_eq_neg_iterate_pfrMax2_neg] at hn
    exact neg_eq_zero.mp hn
  · right
    rw [iterate_pfrMin2_eq_neg_iterate_pfrMax2_neg, vecComparable_iff]
    rw [vecComparable_iff] at hcomp
    simp only [Pi.le_def, Pi.zero_apply, Left.nonneg_neg_iff, Left.neg_nonpos_iff]
    exact hcomp.symm

end Papers.arxiv_2502_19923
