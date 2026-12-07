module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danilo Antonio Caprio, "The coordinate functions of the Heighway dragon curve", arXiv:2506.05541
(2025-06-24), https://arxiv.org/abs/2506.05541. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angle Words, Pascal Multiplicity Profile, and Segment Counts for Dragon Curves

This module formalizes the combinatorial and trigonometric foundations of the generalized Heighway
dragon curve $\mathcal{D}_\theta$ from Sections 2 and 3 of Danilo Antonio Caprio,
*The coordinate functions of the Heighway dragon curve* (`arXiv:2506.05541v2`):
the angle parameter $\alpha = (\pi - \theta) / 2$, the alternating angle-word substitution $\psi$,
the angle words $b_k = \psi^k(0)$, the angle-multiplicity relation $\sim$, Pascal's triangle
multiplicity lemma, and combinatorial/trigonometric lower bounds on the number of non-degenerate
segments at level $k$ (for both rational and irrational angles).

## Main declarations

- **Angle parameter & bounds**: `Papers.arxiv_2506_05541.dragonAlpha`,
  `Papers.arxiv_2506_05541.dragonAlpha_def`,
  `Papers.arxiv_2506_05541.dragonAlpha_pi`, `Papers.arxiv_2506_05541.dragonAlpha_pi_div_two`,
  `Papers.arxiv_2506_05541.dragonAlpha_pi_sub`,
  `Papers.arxiv_2506_05541.dragonAlpha_two_pi_sub`,
  `Papers.arxiv_2506_05541.two_mul_dragonAlpha`,
  `Papers.arxiv_2506_05541.continuous_dragonAlpha`,
  `Papers.arxiv_2506_05541.dragonAlpha_mem_Ioo`,
  `Papers.arxiv_2506_05541.one_lt_two_mul_cos_dragonAlpha`,
  `Papers.arxiv_2506_05541.cos_dragonAlpha_pos`,
  `Papers.arxiv_2506_05541.cos_dragonAlpha_le_one`,
  `Papers.arxiv_2506_05541.sin_two_mul_dragonAlpha_ne_zero`,
  `Papers.arxiv_2506_05541.cos_dragonAlpha_lt_one`.
- **Alternating substitution $\psi$**: `Papers.arxiv_2506_05541.dragonSubst`,
  `Papers.arxiv_2506_05541.dragonSubst_def`,
  `Papers.arxiv_2506_05541.dragonSubst_nil`, `Papers.arxiv_2506_05541.dragonSubst_cons`,
  `Papers.arxiv_2506_05541.length_dragonSubst`,
  `Papers.arxiv_2506_05541.getElem_dragonSubst_two_mul_of_even`,
  `Papers.arxiv_2506_05541.getElem_dragonSubst_two_mul_add_one_of_even`,
  `Papers.arxiv_2506_05541.getElem_dragonSubst_two_mul_of_odd`,
  `Papers.arxiv_2506_05541.getElem_dragonSubst_two_mul_add_one_of_odd`,
  `Papers.arxiv_2506_05541.dragonSubst_neg_map_neg`,
  `Papers.arxiv_2506_05541.multiset_dragonSubst`.
- **Angle words $b_k$**: `Papers.arxiv_2506_05541.dragonAngles`,
  `Papers.arxiv_2506_05541.dragonAngles_def`,
  `Papers.arxiv_2506_05541.dragonAngles_zero`, `Papers.arxiv_2506_05541.dragonAngles_succ`,
  `Papers.arxiv_2506_05541.length_dragonAngles`, `Papers.arxiv_2506_05541.dragonAngle`,
  `Papers.arxiv_2506_05541.dragonAngle_def`,
  `Papers.arxiv_2506_05541.dragonAngle_zero`,
  `Papers.arxiv_2506_05541.cos_dragonAngle_pair_sum`,
  `Papers.arxiv_2506_05541.sin_dragonAngle_pair_sum`,
  `Papers.arxiv_2506_05541.dragonAngles_neg`,
  `Papers.arxiv_2506_05541.dragonAngle_neg`,
  `Papers.arxiv_2506_05541.exists_int_mul_eq_dragonAngle`,
  `Papers.arxiv_2506_05541.mem_dragonAngles_int_mul`,
  `Papers.arxiv_2506_05541.continuous_dragonAngle`.
- **Multiplicity profile $\sim$ and Pascal's triangle lemma**:
  `Papers.arxiv_2506_05541.HasAngleProfile`,
  `Papers.arxiv_2506_05541.hasAngleProfile_def`, `Papers.arxiv_2506_05541.hasAngleProfile_iff`,
  `Papers.arxiv_2506_05541.hasAngleProfile_dragonAngles_pascal`.
- **Non-degenerate segment counts & rational-angle minima**:
  `Papers.arxiv_2506_05541.sum_choose_le_two_pow_pred_of_no_adj`,
  `Papers.arxiv_2506_05541.abs_sin_two_mul_le_abs_cos_add`,
  `Papers.arxiv_2506_05541.abs_sin_two_mul_le_abs_sin_add`,
  `Papers.arxiv_2506_05541.card_filter_abs_cos_dragonAngle_ge`,
  `Papers.arxiv_2506_05541.card_filter_abs_sin_dragonAngle_ge`,
  `Papers.arxiv_2506_05541.rationalCosMin`,
  `Papers.arxiv_2506_05541.rationalCosMin_def`, `Papers.arxiv_2506_05541.rationalSinMin`,
  `Papers.arxiv_2506_05541.rationalSinMin_def`,
  `Papers.arxiv_2506_05541.rationalCosMin_pos`, `Papers.arxiv_2506_05541.rationalSinMin_pos`,
  `Papers.arxiv_2506_05541.rationalCosMin_le_abs_cos_dragonAngle`,
  `Papers.arxiv_2506_05541.rationalSinMin_le_abs_sin_dragonAngle`,
  `Papers.arxiv_2506_05541.card_filter_cos_dragonAngle_ne_zero`,
  `Papers.arxiv_2506_05541.card_filter_sin_dragonAngle_ne_zero`,
  `Papers.arxiv_2506_05541.sin_two_mul_ne_zero_of_rat`.

## Source correspondence

- Section 2 (lines 149–169, `dragoncurve.tex`): `dragonAlpha`, `dragonSubst`, `dragonAngles`,
  `dragonAngle`, `cos_dragonAngle_pair_sum`, `sin_dragonAngle_pair_sum`, and `dragonAngle_neg`
  (reflecting the symmetry $\theta \mapsto 2\pi - \theta$ from line 107). Note that line 151 writes
  $B = \{n\alpha : n \ge 0\}$ for the angle alphabet, whereas the alternating substitution produces
  signed integer multiples $(k - 2i)\alpha$ (`mem_dragonAngles_int_mul`), which reduce to
  nonnegative multiples $\{0, \dots, (q - 1)\alpha\}$ only modulo $2\pi$ in the rational case
  $\alpha = 2\pi p / q$; see `README.md#formalization-notes`.
- Section 3, Definition 3.3 ($\sim$, lines 470–472): `HasAngleProfile`.
- Section 3, Lemma 3.4 (lines 482–548): `hasAngleProfile_dragonAngles_pascal`.
- Section 3, Lemma 3.5 (lines 550–622) and uniform non-degeneracy lower bounds:
  `rationalCosMin`, `rationalSinMin`, `rationalCosMin_pos`, `rationalSinMin_pos`,
  `rationalCosMin_le_abs_cos_dragonAngle`, `rationalSinMin_le_abs_sin_dragonAngle`,
  `sum_choose_le_two_pow_pred_of_no_adj`, `card_filter_abs_cos_dragonAngle_ge`,
  `card_filter_abs_sin_dragonAngle_ge`, `card_filter_cos_dragonAngle_ne_zero`,
  `card_filter_sin_dragonAngle_ne_zero` (the combinatorial no-adjacent-indices bound proves the
  $2^{k-1}$ non-degeneracy count uniformly for all $k \ge 1$ and all angles with
  $\sin(2\alpha) \neq 0$, covering both even/odd $k$ and irrational angles).
-/

@[expose] public section

namespace Papers.arxiv_2506_05541

/-! ### Angle Parameter `dragonAlpha` and Trigonometric Bounds -/

section DragonAlpha

/-- The rotation angle parameter $\alpha = (\pi - \theta) / 2$ associated to the dragon curve
angle $\theta$. -/
noncomputable def dragonAlpha (θ : ℝ) : ℝ := (Real.pi - θ) / 2

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonAlpha`. -/
theorem dragonAlpha_def (θ : ℝ) : dragonAlpha θ = (Real.pi - θ) / 2 :=
  rfl

/-- At $\theta = \pi$, the dragon rotation parameter vanishes: `dragonAlpha Real.pi = 0`. -/
@[simp, grind =]
theorem dragonAlpha_pi : dragonAlpha Real.pi = 0 := by
  simp [dragonAlpha_def]

/-- At the classical right-angle dragon curve $\theta = \pi / 2$, `dragonAlpha (π / 2) = π / 4`. -/
@[simp, grind =]
theorem dragonAlpha_pi_div_two : dragonAlpha (Real.pi / 2) = Real.pi / 4 := by
  rw [dragonAlpha_def]
  ring

/-- Inverse relation between $\theta = \pi - 2\alpha$ and `dragonAlpha θ`. -/
@[simp, grind =]
theorem dragonAlpha_pi_sub (α : ℝ) : dragonAlpha (Real.pi - 2 * α) = α := by
  rw [dragonAlpha_def]
  ring

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ negates `dragonAlpha`. -/
@[simp, grind =]
theorem dragonAlpha_two_pi_sub (θ : ℝ) : dragonAlpha (2 * Real.pi - θ) = -dragonAlpha θ := by
  rw [dragonAlpha_def, dragonAlpha_def]
  ring

/-- Doubled rotation parameter identity `2 * dragonAlpha θ = Real.pi - θ`. -/
@[simp, grind =]
theorem two_mul_dragonAlpha (θ : ℝ) : 2 * dragonAlpha θ = Real.pi - θ := by
  rw [dragonAlpha_def]
  ring

/-- Continuity of the angle parameter map $\theta \mapsto (\pi - \theta) / 2$. -/
theorem continuous_dragonAlpha : Continuous dragonAlpha := by
  have h : dragonAlpha = fun θ ↦ (Real.pi - θ) / 2 := funext dragonAlpha_def
  rw [h]
  fun_prop

/-- If $\theta \in (\pi / 3, 5\pi / 3)$, then $\alpha = (\pi - \theta) / 2 \in (-\pi / 3, \pi / 3)$.
-/
theorem dragonAlpha_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonAlpha θ ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
  rw [dragonAlpha_def, Set.mem_Ioo]
  rcases hθ with ⟨hlo, hhi⟩
  constructor <;> linarith

/-- If $\alpha \in (-\pi / 3, \pi / 3)$, then $1 < 2 \cos \alpha$. -/
private theorem one_lt_two_mul_cos_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3)) :
    1 < 2 * Real.cos α := by
  rcases hα with ⟨hlo, hhi⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : Real.cos (Real.pi / 3) < Real.cos α := by
    by_cases h0 : 0 ≤ α
    · exact Real.strictAntiOn_cos ⟨h0, by linarith⟩
        ⟨by linarith, by linarith⟩ hhi
    · push Not at h0
      rw [← Real.cos_neg α]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.cos_pi_div_three] at hhalf
  linarith

/-- If $\theta \in (\pi / 3, 5\pi / 3)$, then $1 < 2 \cos(\mathrm{dragonAlpha}\ \theta)$. -/
theorem one_lt_two_mul_cos_dragonAlpha {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    1 < 2 * Real.cos (dragonAlpha θ) :=
  one_lt_two_mul_cos_of_mem_Ioo (dragonAlpha_mem_Ioo hθ)

/-- If $\theta \in (\pi / 3, 5\pi / 3)$, then $\cos(\mathrm{dragonAlpha}\ \theta) > 0$. -/
theorem cos_dragonAlpha_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    0 < Real.cos (dragonAlpha θ) := by
  linarith [one_lt_two_mul_cos_dragonAlpha hθ]

/-- For every $\theta \in \mathbb{R}$, $\cos(\mathrm{dragonAlpha}\ \theta) \le 1$. -/
theorem cos_dragonAlpha_le_one (θ : ℝ) : Real.cos (dragonAlpha θ) ≤ 1 :=
  Real.cos_le_one _

/-- If $\theta \in (\pi / 3, 5\pi / 3)$ and $\theta \neq \pi$, then
$\sin(2 \cdot \mathrm{dragonAlpha}\ \theta) \neq 0$. -/
theorem sin_two_mul_dragonAlpha_ne_zero {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) :
    Real.sin (2 * dragonAlpha θ) ≠ 0 := by
  rw [two_mul_dragonAlpha, Real.sin_pi_sub]
  rcases hθ with ⟨hlo, hhi⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt).ne'
  · have hsub : 0 < 2 * Real.pi - θ ∧ 2 * Real.pi - θ < Real.pi := ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin (2 * Real.pi - θ) :=
      Real.sin_pos_of_pos_of_lt_pi hsub.1 hsub.2
    rw [Real.sin_two_pi_sub] at hsin_pos
    linarith

/-- If $\theta \in (\pi / 3, 5\pi / 3)$ and $\theta \neq \pi$, then
$\cos(\mathrm{dragonAlpha}\ \theta) < 1$. -/
theorem cos_dragonAlpha_lt_one {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) :
    Real.cos (dragonAlpha θ) < 1 := by
  have hmem := dragonAlpha_mem_Ioo hθ
  rcases hmem with ⟨hlo, hhi⟩
  have hne0 : dragonAlpha θ ≠ 0 := by
    intro h0
    apply hne
    have h2 : 2 * dragonAlpha θ = 0 := by rw [h0]; ring
    rw [two_mul_dragonAlpha] at h2
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.cos_zero]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · rw [← Real.cos_neg (dragonAlpha θ)]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  · exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨hgt.le, by linarith⟩ hgt

end DragonAlpha

/-! ### Alternating Angle-Word Substitution `dragonSubst` -/

section DragonSubst

/-- The alternating angle-word substitution $\psi_\alpha$: at 0-based even index `i` (1-based odd),
`a` expands to `[a + α, a - α]`; at 0-based odd index `i` (1-based even), `a` expands to
`[a - α, a + α]`. -/
noncomputable def dragonSubst (α : ℝ) (w : List ℝ) : List ℝ :=
  w.zipIdx.flatMap fun (a, i) ↦ if Even i then [a + α, a - α] else [a - α, a + α]

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonSubst`. -/
theorem dragonSubst_def (α : ℝ) (w : List ℝ) :
    dragonSubst α w =
      w.zipIdx.flatMap fun (a, i) ↦ if Even i then [a + α, a - α] else [a - α, a + α] :=
  rfl

/-- Empty word base case for `Papers.arxiv_2506_05541.dragonSubst`. -/
@[simp, grind =]
theorem dragonSubst_nil (α : ℝ) : dragonSubst α [] = [] :=
  rfl

/-- Alternating cons equation for `Papers.arxiv_2506_05541.dragonSubst`: prepending `a` yields `a
+ α :: a - α`
followed by the negated-parameter substitution on the tail. -/
@[simp, grind =]
theorem dragonSubst_cons (α a : ℝ) (w : List ℝ) :
    dragonSubst α (a :: w) = (a + α) :: (a - α) :: dragonSubst (-α) w := by
  rw [dragonSubst_def, dragonSubst_def, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map]
  simp only [Even.zero, ↓reduceIte, List.cons_append, List.nil_append]
  congr 2
  refine List.flatMap_congr fun p _ ↦ ?_
  rcases p with ⟨x, i⟩
  simp only [Prod.map_apply, id_eq]
  by_cases hi : Even i
  · have hi1 : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using hi
    simp [hi, hi1, sub_eq_add_neg]
  · have hi1 : Even (i + 1) := by simpa [Nat.even_add_one] using hi
    simp [hi, hi1, sub_eq_add_neg]

/-- Length preservation for `Papers.arxiv_2506_05541.dragonSubst`: substitution doubles word
length. -/
@[simp, grind =]
theorem length_dragonSubst (α : ℝ) (w : List ℝ) :
    (dragonSubst α w).length = 2 * w.length := by
  induction w generalizing α with
  | nil => simp
  | cons a w ih =>
    rw [dragonSubst_cons]
    simp [ih]
    ring

/-- Unified `getElem` evaluation of `dragonSubst α w` at index `2 * i`. -/
theorem getElem_dragonSubst_two_mul (α : ℝ) (w : List ℝ) {i : ℕ} (hi : i < w.length) :
    (dragonSubst α w)[2 * i]'(by rw [length_dragonSubst]; omega) =
      w[i] + if Even i then α else -α := by
  induction w generalizing α i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp [dragonSubst_cons]
    | succ j =>
      have hj : j < w.length := by simpa using hi
      have hidx : 2 * (j + 1) = (2 * j) + 2 := by omega
      simp only [dragonSubst_cons]
      have heq : ((a + α) :: (a - α) :: dragonSubst (-α) w)[2 * (j + 1)]'(by
          simp only [List.length_cons, length_dragonSubst]
          omega) =
          (dragonSubst (-α) w)[2 * j]'(by rw [length_dragonSubst]; omega) := by
        simp [hidx]
      rw [heq, ih (-α) hj]
      by_cases hj' : Even j <;> simp [hj', Nat.even_add_one]

/-- Unified `getElem` evaluation of `dragonSubst α w` at index `2 * i + 1`. -/
theorem getElem_dragonSubst_two_mul_add_one (α : ℝ) (w : List ℝ) {i : ℕ} (hi : i < w.length) :
    (dragonSubst α w)[2 * i + 1]'(by rw [length_dragonSubst]; omega) =
      w[i] - if Even i then α else -α := by
  induction w generalizing α i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp [dragonSubst_cons]
    | succ j =>
      have hj : j < w.length := by simpa using hi
      have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      simp only [dragonSubst_cons]
      have heq : ((a + α) :: (a - α) :: dragonSubst (-α) w)[2 * (j + 1) + 1]'(by
          simp only [List.length_cons, length_dragonSubst]
          omega) =
          (dragonSubst (-α) w)[2 * j + 1]'(by rw [length_dragonSubst]; omega) := by
        simp [hidx]
      rw [heq, ih (-α) hj]
      by_cases hj' : Even j <;> simp [hj', Nat.even_add_one]

/-- Even-index `getElem` evaluation of `dragonSubst α w` at `2 * i`. -/
theorem getElem_dragonSubst_two_mul_of_even (α : ℝ) (w : List ℝ) {i : ℕ} (hi : i < w.length)
    (heven : Even i) :
    (dragonSubst α w)[2 * i]'(by rw [length_dragonSubst]; omega) = w[i] + α := by
  simp [getElem_dragonSubst_two_mul α w hi, heven]

/-- Even-index `getElem` evaluation of `dragonSubst α w` at `2 * i + 1`. -/
theorem getElem_dragonSubst_two_mul_add_one_of_even (α : ℝ) (w : List ℝ) {i : ℕ}
    (hi : i < w.length) (heven : Even i) :
    (dragonSubst α w)[2 * i + 1]'(by rw [length_dragonSubst]; omega) = w[i] - α := by
  simp [getElem_dragonSubst_two_mul_add_one α w hi, heven]

/-- Odd-index `getElem` evaluation of `dragonSubst α w` at `2 * i`. -/
theorem getElem_dragonSubst_two_mul_of_odd (α : ℝ) (w : List ℝ) {i : ℕ} (hi : i < w.length)
    (hodd : Odd i) :
    (dragonSubst α w)[2 * i]'(by rw [length_dragonSubst]; omega) = w[i] - α := by
  simp [getElem_dragonSubst_two_mul α w hi, Nat.not_even_iff_odd.mpr hodd, sub_eq_add_neg]

/-- Odd-index `getElem` evaluation of `dragonSubst α w` at `2 * i + 1`. -/
theorem getElem_dragonSubst_two_mul_add_one_of_odd (α : ℝ) (w : List ℝ) {i : ℕ}
    (hi : i < w.length) (hodd : Odd i) :
    (dragonSubst α w)[2 * i + 1]'(by rw [length_dragonSubst]; omega) = w[i] + α := by
  simp [getElem_dragonSubst_two_mul_add_one α w hi, Nat.not_even_iff_odd.mpr hodd]

/-- Negation symmetry of the substitution $\psi$: `dragonSubst (-α) (w.map Neg.neg)` equals
`(dragonSubst α w).map Neg.neg`. -/
theorem dragonSubst_neg_map_neg (α : ℝ) (w : List ℝ) :
    dragonSubst (-α) (w.map Neg.neg) = (dragonSubst α w).map Neg.neg := by
  induction w generalizing α with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, dragonSubst_cons, ih (-α)]
    refine congr_arg₂ (· :: ·) (by ring) (congr_arg₂ (· :: ·) (by ring) rfl)

/-- Regardless of alternating parity, every element `a` of `w` contributes the multiset
`{a + α, a - α}` under `dragonSubst α`. -/
theorem multiset_dragonSubst (α : ℝ) (w : List ℝ) :
    Multiset.ofList (dragonSubst α w) = (Multiset.ofList w).bind fun a ↦ {a + α, a - α} := by
  induction w generalizing α with
  | nil => simp
  | cons a w ih =>
    rw [dragonSubst_cons]
    have hcons : Multiset.ofList ((a + α) :: (a - α) :: dragonSubst (-α) w) =
        {a + α, a - α} + Multiset.ofList (dragonSubst (-α) w) := by
      simp only [← Multiset.cons_coe, Multiset.insert_eq_cons, Multiset.singleton_add,
        Multiset.cons_add]
    rw [hcons, ih (-α)]
    have hrhs : (Multiset.ofList (a :: w)).bind (fun x ↦ ({x + α, x - α} : Multiset ℝ)) =
        {a + α, a - α} + (Multiset.ofList w).bind fun x ↦ {x + α, x - α} := by
      rw [← Multiset.cons_coe, Multiset.cons_bind]
    rw [hrhs]
    congr 1
    refine Multiset.bind_congr fun b _ ↦ ?_
    rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg]
    exact Multiset.pair_comm _ _

end DragonSubst

/-! ### Angle Words `dragonAngles` and Indexed Angles `dragonAngle` -/

section DragonAngles

/-- The $k$-th dragon angle word $b_k = \psi_\alpha^k([0])$, encoding the $2^k$ segment angles at
iteration $k$. -/
noncomputable def dragonAngles (α : ℝ) (k : ℕ) : List ℝ :=
  (dragonSubst α)^[k] [0]

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonAngles`. -/
theorem dragonAngles_def (α : ℝ) (k : ℕ) :
    dragonAngles α k = (dragonSubst α)^[k] [0] :=
  rfl

/-- Initial angle word at iteration $k = 0$: `dragonAngles α 0 = [0]`. -/
@[simp, grind =]
theorem dragonAngles_zero (α : ℝ) : dragonAngles α 0 = [0] :=
  rfl

/-- Recursive step for `Papers.arxiv_2506_05541.dragonAngles`: $b_{k+1} = \psi_\alpha(b_k)$. -/
theorem dragonAngles_succ (α : ℝ) (k : ℕ) :
    dragonAngles α (k + 1) = dragonSubst α (dragonAngles α k) :=
  Function.iterate_succ_apply' (dragonSubst α) k [0]

/-- The $k$-th dragon angle word has length $2^k$. -/
@[simp, grind =]
theorem length_dragonAngles (α : ℝ) (k : ℕ) : (dragonAngles α k).length = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dragonAngles_succ, length_dragonSubst, ih, pow_succ']

/-- The $i$-th segment angle $b_{k, i}$ (0-based `i : Fin (2 ^ k)`) of the level-$k$ dragon
curve with parameter $\alpha$. -/
noncomputable def dragonAngle (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) : ℝ :=
  (dragonAngles α k)[i.1]'(by rw [length_dragonAngles]; exact i.2)

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonAngle`. -/
theorem dragonAngle_def (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonAngle α k i = (dragonAngles α k)[i.1]'(by rw [length_dragonAngles]; exact i.2) :=
  rfl

/-- At level $k = 0$, the unique segment angle is $0$. -/
@[simp, grind =]
theorem dragonAngle_zero (α : ℝ) (i : Fin (2 ^ 0)) : dragonAngle α 0 i = 0 := by
  rcases i with ⟨i, hi⟩
  have hi0 : i = 0 := by omega
  subst hi0
  rfl

/-- Evaluation of `dragonAngle α (k + 1)` at an even child index `2 * i.1`. -/
theorem dragonAngle_two_mul (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonAngle α (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ =
      dragonAngle α k i + if Even i.1 then α else -α := by
  rw [dragonAngle_def, dragonAngle_def]
  simp only [dragonAngles_succ]
  exact getElem_dragonSubst_two_mul α (dragonAngles α k) (by rw [length_dragonAngles]; exact i.2)

/-- Evaluation of `dragonAngle α (k + 1)` at an odd child index `2 * i.1 + 1`. -/
theorem dragonAngle_two_mul_add_one (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonAngle α (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩ =
      dragonAngle α k i - if Even i.1 then α else -α := by
  rw [dragonAngle_def, dragonAngle_def]
  simp only [dragonAngles_succ]
  exact getElem_dragonSubst_two_mul_add_one α (dragonAngles α k)
    (by rw [length_dragonAngles]; exact i.2)

/-- Cosine pair-sum identity between generations $k$ and $k + 1$:
$\cos b_{k+1, 2i} + \cos b_{k+1, 2i+1} = 2 \cos b_{k, i} \cos \alpha$. -/
theorem cos_dragonAngle_pair_sum (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    Real.cos (dragonAngle α (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩) +
      Real.cos (dragonAngle α (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩) =
      2 * Real.cos (dragonAngle α k i) * Real.cos α := by
  rw [dragonAngle_two_mul, dragonAngle_two_mul_add_one]
  split_ifs <;> simp only [Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg] <;> ring

/-- Sine pair-sum identity between generations $k$ and $k + 1$:
$\sin b_{k+1, 2i} + \sin b_{k+1, 2i+1} = 2 \sin b_{k, i} \cos \alpha$. -/
theorem sin_dragonAngle_pair_sum (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    Real.sin (dragonAngle α (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩) +
      Real.sin (dragonAngle α (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩) =
      2 * Real.sin (dragonAngle α k i) * Real.cos α := by
  rw [dragonAngle_two_mul, dragonAngle_two_mul_add_one]
  split_ifs <;> simp only [Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg] <;> ring

/-- Negation symmetry of dragon angle words: $b_k(-\alpha)$ equals the elementwise negation of
$b_k(\alpha)$, corresponding to reflecting $\theta \mapsto 2\pi - \theta$. -/
theorem dragonAngles_neg (α : ℝ) (k : ℕ) :
    dragonAngles (-α) k = (dragonAngles α k).map Neg.neg := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dragonAngles_succ, dragonAngles_succ, ih, dragonSubst_neg_map_neg]

/-- Negation symmetry of indexed dragon angles: $b_{k, i}(-\alpha) = -b_{k, i}(\alpha)$. -/
@[simp, grind =]
theorem dragonAngle_neg (α : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonAngle (-α) k i = -dragonAngle α k i := by
  rw [dragonAngle_def, dragonAngle_def]
  simp [dragonAngles_neg]

/-- Every indexed segment angle `dragonAngle α k i` equals `(c : ℝ) * α` for a fixed integer `c`
independent of `α`. -/
theorem exists_int_mul_eq_dragonAngle (k : ℕ) (i : Fin (2 ^ k)) :
    ∃ c : ℤ, ∀ α : ℝ, dragonAngle α k i = (c : ℝ) * α := by
  induction k with
  | zero =>
    refine ⟨0, fun α ↦ ?_⟩
    simp
  | succ k ih =>
    have hival : i.1 < 2 * 2 ^ k := by simpa [pow_succ'] using i.2
    let j : Fin (2 ^ k) := ⟨i.1 / 2, by omega⟩
    obtain ⟨c, hc⟩ := ih j
    rcases Nat.even_or_odd' i.1 with ⟨m, hm | hm⟩
    · have hhi : i = ⟨2 * j.1, by have := j.2; rw [pow_succ']; omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [hhi]
      by_cases hj : Even j.1
      · refine ⟨c + 1, fun α ↦ ?_⟩
        rw [dragonAngle_two_mul]
        simp [hj, hc α]
        ring
      · refine ⟨c - 1, fun α ↦ ?_⟩
        rw [dragonAngle_two_mul]
        simp [hj, hc α]
        ring
    · have hhi : i = ⟨2 * j.1 + 1, by have := j.2; rw [pow_succ']; omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [hhi]
      by_cases hj : Even j.1
      · refine ⟨c - 1, fun α ↦ ?_⟩
        rw [dragonAngle_two_mul_add_one]
        simp [hj, hc α]
        ring
      · refine ⟨c + 1, fun α ↦ ?_⟩
        rw [dragonAngle_two_mul_add_one]
        simp [hj, hc α]
        ring

/-- Every angle `φ ∈ dragonAngles α k` is an integer multiple `(c : ℝ) * α`. -/
theorem mem_dragonAngles_int_mul {α : ℝ} {k : ℕ} {φ : ℝ} (hφ : φ ∈ dragonAngles α k) :
    ∃ c : ℤ, φ = (c : ℝ) * α := by
  rw [List.mem_iff_getElem] at hφ
  rcases hφ with ⟨idx, hidx, rfl⟩
  have hlt : idx < 2 ^ k := by rwa [← length_dragonAngles α k]
  obtain ⟨c, hc⟩ := exists_int_mul_eq_dragonAngle k ⟨idx, hlt⟩
  exact ⟨c, hc α⟩

/-- For fixed level `k` and segment index `i`, `α ↦ dragonAngle α k i` is continuous. -/
theorem continuous_dragonAngle (k : ℕ) (i : Fin (2 ^ k)) :
    Continuous (fun α : ℝ ↦ dragonAngle α k i) := by
  obtain ⟨c, hc⟩ := exists_int_mul_eq_dragonAngle k i
  simp_rw [hc]
  fun_prop

end DragonAngles

/-! ### Angle-Multiplicity Profile `HasAngleProfile` and Pascal's Triangle Lemma -/

section AngleProfile

/-- The angle-multiplicity relation
$\mathcal{D}_k \sim \{(\eta_0, \theta_0), \dots, (\eta_l, \theta_l)\}$:
the multiset of segment angles in $b_k(\alpha)$ agrees with the multiset obtained by repeating each
angle $p.2$ with multiplicity $p.1$. -/
def HasAngleProfile (α : ℝ) (k : ℕ) (profile : List (ℕ × ℝ)) : Prop :=
  Multiset.ofList (dragonAngles α k) =
    (profile.map fun p ↦ Multiset.replicate p.1 p.2).sum

/-- Definitional unfolding of `Papers.arxiv_2506_05541.HasAngleProfile`. -/
theorem hasAngleProfile_def (α : ℝ) (k : ℕ) (profile : List (ℕ × ℝ)) :
    HasAngleProfile α k profile =
      (Multiset.ofList (dragonAngles α k) =
        (profile.map fun p ↦ Multiset.replicate p.1 p.2).sum) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2506_05541.HasAngleProfile`. -/
@[simp, grind =]
theorem hasAngleProfile_iff (α : ℝ) (k : ℕ) (profile : List (ℕ × ℝ)) :
    HasAngleProfile α k profile ↔
      Multiset.ofList (dragonAngles α k) =
        (profile.map fun p ↦ Multiset.replicate p.1 p.2).sum :=
  Iff.rfl

private theorem bind_replicate {M N : Type*} (n : ℕ) (a : M) (f : M → Multiset N) :
    (Multiset.replicate n a).bind f = n • f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul, add_comm]

private theorem bind_finset_sum {ι M N : Type*} (s : Finset ι) (g : ι → Multiset M)
    (f : M → Multiset N) :
    (∑ i ∈ s, g i).bind f = ∑ i ∈ s, (g i).bind f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.add_bind, ih, Finset.sum_insert ha]

private theorem list_sum_map_range (n : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- **Pascal's triangle multiplicity lemma**: for all `α : ℝ` and `k : ℕ`, the angle word
`dragonAngles α k` realizes the binomial angle profile
`[(C(k, i), (k - 2 * i) * α) | 0 ≤ i ≤ k]`. -/
theorem hasAngleProfile_dragonAngles_pascal (α : ℝ) (k : ℕ) :
    HasAngleProfile α k
      ((List.range (k + 1)).map fun i ↦ (Nat.choose k i, ((k : ℝ) - 2 * (i : ℝ)) * α)) := by
  rw [hasAngleProfile_iff, List.map_map]
  change Multiset.ofList (dragonAngles α k) =
    ((List.range (k + 1)).map fun i ↦
      Multiset.replicate (Nat.choose k i) (((k : ℝ) - 2 * (i : ℝ)) * α)).sum
  rw [list_sum_map_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dragonAngles_succ, multiset_dragonSubst, ih, bind_finset_sum]
    have hstep : ∀ i : ℕ,
        (Multiset.replicate (Nat.choose k i) (((k : ℝ) - 2 * (i : ℝ)) * α)).bind
            (fun a ↦ ({a + α, a - α} : Multiset ℝ)) =
          Multiset.replicate (Nat.choose k i) ((((k + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * α) +
            Multiset.replicate (Nat.choose k i)
              ((((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * α) := by
      intro i
      rw [bind_replicate]
      have hpair : ({((k : ℝ) - 2 * (i : ℝ)) * α + α, ((k : ℝ) - 2 * (i : ℝ)) * α - α} :
          Multiset ℝ) =
          {(((k + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * α} +
            {(((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * α} := by
        have h1 : ((k : ℝ) - 2 * (i : ℝ)) * α + α =
            (((k + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * α := by
          push_cast; ring
        have h2 : ((k : ℝ) - 2 * (i : ℝ)) * α - α =
            (((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * α := by
          push_cast; ring
        rw [h1, h2]
        rfl
      rw [hpair, smul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton]
    simp_rw [hstep, Finset.sum_add_distrib]
    let θ : ℕ → ℝ := fun i ↦ (((k + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * α
    have hfirst :
        (∑ i ∈ Finset.range (k + 1), Multiset.replicate (Nat.choose k i) (θ i)) =
          Multiset.replicate (Nat.choose (k + 1) 0) (θ 0) +
            ∑ i ∈ Finset.range (k + 1), Multiset.replicate (Nat.choose k (i + 1)) (θ (i + 1)) := by
      rw [Finset.sum_range_succ']
      have hzero : Multiset.replicate (Nat.choose k (k + 1)) (θ (k + 1)) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Multiset.replicate_zero]
      have htail :
          (∑ i ∈ Finset.range (k + 1), Multiset.replicate (Nat.choose k (i + 1)) (θ (i + 1))) =
            ∑ i ∈ Finset.range k, Multiset.replicate (Nat.choose k (i + 1)) (θ (i + 1)) := by
        rw [Finset.sum_range_succ, hzero, add_zero]
      rw [htail, Nat.choose_zero_right, Nat.choose_zero_right, add_comm]
    change (∑ i ∈ Finset.range (k + 1), Multiset.replicate (Nat.choose k i) (θ i)) +
        (∑ i ∈ Finset.range (k + 1), Multiset.replicate (Nat.choose k i) (θ (i + 1))) =
      ∑ i ∈ Finset.range (k + 2), Multiset.replicate (Nat.choose (k + 1) i) (θ i)
    rw [hfirst, add_assoc, ← Finset.sum_add_distrib]
    have hcomb : ∀ i : ℕ,
        Multiset.replicate (Nat.choose k (i + 1)) (θ (i + 1)) +
          Multiset.replicate (Nat.choose k i) (θ (i + 1)) =
          Multiset.replicate (Nat.choose (k + 1) (i + 1)) (θ (i + 1)) := by
      intro i
      rw [← Multiset.replicate_add, add_comm (Nat.choose k (i + 1)), ← Nat.choose_succ_succ]
    simp_rw [hcomb]
    rw [add_comm, ← Finset.sum_range_succ'
      (fun i ↦ Multiset.replicate (Nat.choose (k + 1) i) (θ i))]

/-- Exact binomial sum formula for the number of segments at level `k` whose angle satisfies `P`. -/
theorem card_filter_dragonAngle_eq_sum_choose (α : ℝ) (k : ℕ) (P : ℝ → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (2 ^ k) ↦ P (dragonAngle α k i)).card =
      ∑ i ∈ Finset.range (k + 1),
        if P (((k : ℝ) - 2 * (i : ℝ)) * α) then Nat.choose k i else 0 := by
  have hofFn : List.ofFn (fun i : Fin (2 ^ k) ↦ dragonAngle α k i) = dragonAngles α k := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [dragonAngle_def]
  have hcard_lhs :
      (Finset.univ.filter fun i : Fin (2 ^ k) ↦ P (dragonAngle α k i)).card =
        ((Multiset.ofList (dragonAngles α k)).filter P).card := by
    have hm : Multiset.ofList (dragonAngles α k) =
        Finset.univ.val.map (fun i : Fin (2 ^ k) ↦ dragonAngle α k i) := by
      rw [← hofFn, List.ofFn_eq_map]
      simp [Fin.univ_def]
    rw [hm, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hcard_lhs]
  have hprof := hasAngleProfile_dragonAngles_pascal α k
  rw [hasAngleProfile_iff, List.map_map] at hprof
  change ((Multiset.ofList (dragonAngles α k)).filter P).card = _
  rw [hprof]
  have hsum : ∀ (l : List (Multiset ℝ)),
      ((l.sum).filter P).card = (l.map fun m ↦ (m.filter P).card).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.sum_cons, Multiset.filter_add, Multiset.card_add, List.map_cons, ih]
  rw [hsum, List.map_map, list_sum_map_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_def]
  by_cases hP : P (((k : ℝ) - 2 * (i : ℝ)) * α)
  · have hfilt :
        (Multiset.replicate (Nat.choose k i) (((k : ℝ) - 2 * (i : ℝ)) * α)).filter P =
          Multiset.replicate (Nat.choose k i) (((k : ℝ) - 2 * (i : ℝ)) * α) :=
      Multiset.filter_eq_self.mpr fun a ha ↦ by
        rw [Multiset.mem_replicate] at ha
        rcases ha with ⟨_, rfl⟩
        exact hP
    simp only [hP, ↓reduceIte, hfilt, Multiset.card_replicate]
  · simp only [hP, ↓reduceIte, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩
    exact hP

end AngleProfile

/-! ### Combinatorial and Trigonometric Lower Bounds on Non-Degenerate Segments -/

section NonDegenerateCounts

/-- For $k \ge 1$, any subset $S \subseteq \{0, \dots, k\}$ containing no adjacent pair $i, i+1$
has binomial sum $\sum_{i \in S} \binom{k}{i} \le 2^{k-1}$. -/
theorem sum_choose_le_two_pow_pred_of_no_adj {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS_le : ∀ i ∈ S, i ≤ k) (hS_adj : ∀ i ∈ S, i + 1 ∉ S) :
    ∑ i ∈ S, Nat.choose k i ≤ 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  let f : ℕ → Finset ℕ := fun i ↦ ({i - 1, i} : Finset ℕ) ∩ Finset.range (m + 1)
  have hf_sum : ∀ i ∈ S, Nat.choose (m + 1) i = ∑ j ∈ f i, Nat.choose m j := by
    intro i hi
    have hle := hS_le i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hf0 : f 0 = {0} := by
        ext j
        simp [f]
      rw [hf0, Finset.sum_singleton, Nat.choose_zero_right, Nat.choose_zero_right]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hle) with hjlt | hjeq
      · have hfj : f (j + 1) = {j, j + 1} := by
          ext r
          simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_range, Nat.add_sub_cancel]
          constructor
          · rintro ⟨hr, _⟩
            exact hr
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by omega⟩
            · exact ⟨Or.inr rfl, by omega⟩
        rw [hfj, Finset.sum_pair (by omega), Nat.choose_succ_succ]
      · have hfm : f (j + 1) = {m} := by
          rw [hjeq]
          ext r
          simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_range, Nat.add_sub_cancel]
          constructor
          · rintro ⟨rfl | rfl, hr⟩
            · rfl
            · omega
          · rintro rfl
            exact ⟨Or.inl rfl, by omega⟩
        rw [hfm, Finset.sum_singleton, hjeq, Nat.choose_self, Nat.choose_self]
  have hf_disj : (S : Set ℕ).PairwiseDisjoint f := by
    intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hmem : ∀ i, j ∈ f i → i = j ∨ i = j + 1 := by
      intro i hji
      simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hji
      rcases hji.1 with rfl | rfl
      · omega
      · left; rfl
    rcases hmem i₁ hj₁ with h1 | h1 <;> rcases hmem i₂ hj₂ with h2 | h2
    · exact hne (h1.trans h2.symm)
    · have : i₂ = i₁ + 1 := by omega
      exact hS_adj i₁ hi₁ (this ▸ hi₂)
    · have : i₁ = i₂ + 1 := by omega
      exact hS_adj i₂ hi₂ (this ▸ hi₁)
    · exact hne (by omega)
  calc
    ∑ i ∈ S, Nat.choose (m + 1) i
        = ∑ i ∈ S, ∑ j ∈ f i, Nat.choose m j := Finset.sum_congr rfl hf_sum
    _ = ∑ j ∈ S.biUnion f, Nat.choose m j := (Finset.sum_biUnion hf_disj).symm
    _ ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose m j := by
        refine Finset.sum_le_sum_of_subset ?_
        intro j hj
        rw [Finset.mem_biUnion] at hj
        rcases hj with ⟨i, _, hji⟩
        exact (Finset.mem_inter.mp hji).2
    _ = 2 ^ m := Nat.sum_range_choose m

/-- Trigonometric separation bound for cosines of angles differing by $2\alpha$:
$|\sin(2\alpha)| \le |\cos \beta| + |\cos(\beta - 2\alpha)|$. -/
theorem abs_sin_two_mul_le_abs_cos_add (α β : ℝ) :
    |Real.sin (2 * α)| ≤ |Real.cos β| + |Real.cos (β - 2 * α)| := by
  have hid : Real.sin (2 * α) =
      Real.sin β * Real.cos (β - 2 * α) - Real.cos β * Real.sin (β - 2 * α) := by
    have harg : 2 * α = β - (β - 2 * α) := by ring
    conv_lhs => rw [harg, Real.sin_sub]
  rw [hid]
  calc
    |Real.sin β * Real.cos (β - 2 * α) - Real.cos β * Real.sin (β - 2 * α)|
        ≤ |Real.sin β * Real.cos (β - 2 * α)| + |Real.cos β * Real.sin (β - 2 * α)| :=
          abs_sub _ _
    _ = |Real.sin β| * |Real.cos (β - 2 * α)| + |Real.cos β| * |Real.sin (β - 2 * α)| := by
          rw [abs_mul, abs_mul]
    _ ≤ 1 * |Real.cos (β - 2 * α)| + |Real.cos β| * 1 := by
          gcongr
          · exact Real.abs_sin_le_one β
          · exact Real.abs_sin_le_one (β - 2 * α)
    _ = |Real.cos β| + |Real.cos (β - 2 * α)| := by ring

/-- Trigonometric separation bound for sines of angles differing by $2\alpha$:
$|\sin(2\alpha)| \le |\sin \beta| + |\sin(\beta - 2\alpha)|$. -/
theorem abs_sin_two_mul_le_abs_sin_add (α β : ℝ) :
    |Real.sin (2 * α)| ≤ |Real.sin β| + |Real.sin (β - 2 * α)| := by
  have hid : Real.sin (2 * α) =
      Real.sin β * Real.cos (β - 2 * α) - Real.cos β * Real.sin (β - 2 * α) := by
    have harg : 2 * α = β - (β - 2 * α) := by ring
    conv_lhs => rw [harg, Real.sin_sub]
  rw [hid]
  calc
    |Real.sin β * Real.cos (β - 2 * α) - Real.cos β * Real.sin (β - 2 * α)|
        ≤ |Real.sin β * Real.cos (β - 2 * α)| + |Real.cos β * Real.sin (β - 2 * α)| :=
          abs_sub _ _
    _ = |Real.sin β| * |Real.cos (β - 2 * α)| + |Real.cos β| * |Real.sin (β - 2 * α)| := by
          rw [abs_mul, abs_mul]
    _ ≤ |Real.sin β| * 1 + 1 * |Real.sin (β - 2 * α)| := by
          gcongr
          · exact Real.abs_cos_le_one (β - 2 * α)
          · exact Real.abs_cos_le_one β
    _ = |Real.sin β| + |Real.sin (β - 2 * α)| := by ring

private theorem card_filter_abs_ge_of_sep {α : ℝ} {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ)
    (hf : ∀ β : ℝ, |Real.sin (2 * α)| ≤ |f β| + |f (β - 2 * α)|) :
    2 ^ (k - 1) ≤
      (Finset.univ.filter fun i : Fin (2 ^ k) ↦
        |Real.sin (2 * α)| / 2 ≤ |f (dragonAngle α k i)|).card := by
  classical
  let c : ℝ := |Real.sin (2 * α)| / 2
  let P : ℝ → Prop := fun x ↦ c ≤ |f x|
  rw [card_filter_dragonAngle_eq_sum_choose α k P]
  let S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ ¬ P (((k : ℝ) - 2 * (i : ℝ)) * α)
  have hS_le : ∀ i ∈ S, i ≤ k := by
    intro i hi
    have := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_range] at this
    omega
  have hS_adj : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi hi1
    have h1 : |f (((k : ℝ) - 2 * (i : ℝ)) * α)| < c := by
      simpa [P] using (Finset.mem_filter.mp hi).2
    have h2 : |f (((k : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * α)| < c := by
      simpa [P] using (Finset.mem_filter.mp hi1).2
    have hshift : ((k : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * α =
        ((k : ℝ) - 2 * (i : ℝ)) * α - 2 * α := by
      push_cast; ring
    rw [hshift] at h2
    have hsep := hf (((k : ℝ) - 2 * (i : ℝ)) * α)
    have hc2 : c + c = |Real.sin (2 * α)| := by simp [c]
    linarith
  have hS_sum : ∑ i ∈ S, Nat.choose k i ≤ 2 ^ (k - 1) :=
    sum_choose_le_two_pow_pred_of_no_adj hk hS_le hS_adj
  have hpart : (∑ i ∈ Finset.range (k + 1),
      if P (((k : ℝ) - 2 * (i : ℝ)) * α) then Nat.choose k i else 0) +
      ∑ i ∈ S, Nat.choose k i = 2 ^ k := by
    rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : ℕ,
        (if P (((k : ℝ) - 2 * (i : ℝ)) * α) then Nat.choose k i else 0) +
          (if ¬ P (((k : ℝ) - 2 * (i : ℝ)) * α) then Nat.choose k i else 0) =
          Nat.choose k i := by
      intro i
      by_cases h : P (((k : ℝ) - 2 * (i : ℝ)) * α) <;> simp [h]
    simp_rw [hterm, Nat.sum_range_choose]
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_succ']
    omega
  omega

/-- Whenever $k \ge 1$, at least $2^{k-1}$ segments of level $k$ satisfy
$|\sin(2\alpha)| / 2 \le |\cos(b_{k, i})|$. -/
theorem card_filter_abs_cos_dragonAngle_ge (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) ≤
      (Finset.univ.filter fun i : Fin (2 ^ k) ↦
        |Real.sin (2 * α)| / 2 ≤ |Real.cos (dragonAngle α k i)|).card :=
  card_filter_abs_ge_of_sep hk Real.cos (abs_sin_two_mul_le_abs_cos_add α)

/-- Whenever $k \ge 1$, at least $2^{k-1}$ segments of level $k$ satisfy
$|\sin(2\alpha)| / 2 \le |\sin(b_{k, i})|$. -/
theorem card_filter_abs_sin_dragonAngle_ge (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) ≤
      (Finset.univ.filter fun i : Fin (2 ^ k) ↦
        |Real.sin (2 * α)| / 2 ≤ |Real.sin (dragonAngle α k i)|).card :=
  card_filter_abs_ge_of_sep hk Real.sin (abs_sin_two_mul_le_abs_sin_add α)

/-- Whenever $\sin(2\alpha) \neq 0$ and $k \ge 1$, at least $2^{k-1}$ segments of level $k$ have
$\cos(b_{k, i}) \neq 0$. -/
theorem card_filter_cos_dragonAngle_ne_zero {α : ℝ} (hsin : Real.sin (2 * α) ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    2 ^ (k - 1) ≤
      (Finset.univ.filter fun i : Fin (2 ^ k) ↦ Real.cos (dragonAngle α k i) ≠ 0).card := by
  refine (card_filter_abs_cos_dragonAngle_ge α hk).trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hpos : 0 < |Real.sin (2 * α)| / 2 := half_pos (abs_pos.mpr hsin)
  exact abs_pos.mp (lt_of_lt_of_le hpos hi)

/-- Whenever $\sin(2\alpha) \neq 0$ and $k \ge 1$, at least $2^{k-1}$ segments of level $k$ have
$\sin(b_{k, i}) \neq 0$. -/
theorem card_filter_sin_dragonAngle_ne_zero {α : ℝ} (hsin : Real.sin (2 * α) ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    2 ^ (k - 1) ≤
      (Finset.univ.filter fun i : Fin (2 ^ k) ↦ Real.sin (dragonAngle α k i) ≠ 0).card := by
  refine (card_filter_abs_sin_dragonAngle_ge α hk).trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hpos : 0 < |Real.sin (2 * α)| / 2 := half_pos (abs_pos.mpr hsin)
  exact abs_pos.mp (lt_of_lt_of_le hpos hi)

/-- For a rational angle parameter $\alpha = (p / q) \cdot 2\pi$ with $0 < p$ and $6p < q$, we have
$\sin(2\alpha) \neq 0$. -/
theorem sin_two_mul_ne_zero_of_rat {α : ℝ} {p q : ℕ} (hp : 0 < p) (hpq : 6 * p < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) : Real.sin (2 * α) ≠ 0 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hlt : (6 : ℝ) * p < q := by exact_mod_cast hpq
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2α_pos : 0 < 2 * α := by
    rw [hα]
    positivity
  have h2α_lt : 2 * α < Real.pi := by
    rw [hα]
    have hmul : 2 * ((p : ℝ) / q * (2 * Real.pi)) = (4 * p : ℝ) / q * Real.pi := by ring
    rw [hmul]
    have hdiv : (4 * p : ℝ) / q < 1 := (div_lt_one hq).mpr (by linarith)
    nlinarith
  exact (Real.sin_pos_of_pos_of_lt_pi h2α_pos h2α_lt).ne'

/-- The rational-angle positive cosine minimum $\lambda_1 = \min_{0 \le j < q} \{|\cos(j\alpha)| :
\cos(j\alpha) \neq 0\}$, defaulting to `0` when the filtered range is empty. -/
noncomputable def rationalCosMin (α : ℝ) (q : ℕ) : ℝ :=
  let s := (Finset.range q).filter fun j : ℕ ↦ Real.cos ((j : ℝ) * α) ≠ 0
  if hs : s.Nonempty then s.inf' hs fun j ↦ |Real.cos ((j : ℝ) * α)| else 0

/-- Definitional unfolding of `Papers.arxiv_2506_05541.rationalCosMin`. -/
theorem rationalCosMin_def (α : ℝ) (q : ℕ) :
    rationalCosMin α q =
      let s := (Finset.range q).filter fun j : ℕ ↦ Real.cos ((j : ℝ) * α) ≠ 0
      if hs : s.Nonempty then s.inf' hs fun j ↦ |Real.cos ((j : ℝ) * α)| else 0 :=
  rfl

/-- The rational-angle positive sine minimum $\lambda_2 = \min_{0 \le j < q} \{|\sin(j\alpha)| :
\sin(j\alpha) \neq 0\}$, defaulting to `0` when the filtered range is empty. -/
noncomputable def rationalSinMin (α : ℝ) (q : ℕ) : ℝ :=
  let s := (Finset.range q).filter fun j : ℕ ↦ Real.sin ((j : ℝ) * α) ≠ 0
  if hs : s.Nonempty then s.inf' hs fun j ↦ |Real.sin ((j : ℝ) * α)| else 0

/-- Definitional unfolding of `Papers.arxiv_2506_05541.rationalSinMin`. -/
theorem rationalSinMin_def (α : ℝ) (q : ℕ) :
    rationalSinMin α q =
      let s := (Finset.range q).filter fun j : ℕ ↦ Real.sin ((j : ℝ) * α) ≠ 0
      if hs : s.Nonempty then s.inf' hs fun j ↦ |Real.sin ((j : ℝ) * α)| else 0 :=
  rfl

/-- For any $q > 0$, `rationalCosMin α q > 0` (since $j = 0$ already satisfies $\cos 0 = 1 \neq 0$).
-/
theorem rationalCosMin_pos {α : ℝ} {q : ℕ} (hq : 0 < q) : 0 < rationalCosMin α q := by
  rw [rationalCosMin_def]
  have hs : ((Finset.range q).filter fun j : ℕ ↦ Real.cos ((j : ℝ) * α) ≠ 0).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩⟩
    simp
  simp only [hs, ↓reduceDIte, Finset.lt_inf'_iff]
  intro j hj
  exact abs_pos.mpr (Finset.mem_filter.mp hj).2

/-- For $\alpha = (p / q) \cdot 2\pi$ with $0 < p$ and $6p < q$, `rationalSinMin α q > 0` (since
$j = 1 < q$ satisfies $\sin \alpha > 0$). -/
theorem rationalSinMin_pos {α : ℝ} {p q : ℕ} (hp : 0 < p) (hpq : 6 * p < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) : 0 < rationalSinMin α q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hlt : (6 : ℝ) * p < q := by exact_mod_cast hpq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hα_lt : α < Real.pi := by
    rw [hα]
    have hmul : (p : ℝ) / q * (2 * Real.pi) = (2 * p : ℝ) / q * Real.pi := by ring
    rw [hmul]
    have hdiv : (2 * p : ℝ) / q < 1 := (div_lt_one hq).mpr (by linarith)
    nlinarith
  have hsin1 : Real.sin (((1 : ℕ) : ℝ) * α) ≠ 0 := by
    simpa using (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
  rw [rationalSinMin_def]
  have hs : ((Finset.range q).filter fun j : ℕ ↦ Real.sin ((j : ℝ) * α) ≠ 0).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsin1⟩⟩
  simp only [hs, ↓reduceDIte, Finset.lt_inf'_iff]
  intro j hj
  exact abs_pos.mpr (Finset.mem_filter.mp hj).2

private theorem exists_mod_range_dragonAngle {α : ℝ} {p q : ℕ} (hq : 0 < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) (k : ℕ) (i : Fin (2 ^ k)) :
    ∃ j ∈ Finset.range q, ∃ m : ℤ,
      dragonAngle α k i = (j : ℝ) * α + (m : ℝ) * (2 * Real.pi) := by
  have hmem : dragonAngle α k i ∈ dragonAngles α k := by
    rw [dragonAngle_def]
    exact List.getElem_mem _
  obtain ⟨c, hc⟩ := mem_dragonAngles_int_mul hmem
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  let r : ℤ := c % q
  have hr0 : 0 ≤ r := Int.emod_nonneg c hqz.ne'
  have hrq : r < q := Int.emod_lt_of_pos c hqz
  refine ⟨r.toNat, Finset.mem_range.mpr (by omega), (c / q) * p, ?_⟩
  have hr_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr0
  have hc_div : (c : ℝ) = (q : ℝ) * ((c / q : ℤ) : ℝ) + (r : ℝ) := by
    have h := Int.emod_add_mul_ediv c q
    have h' : (q : ℤ) * (c / q) + r = c := by simpa [r, add_comm] using h
    exact_mod_cast h'.symm
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hc, hc_div, hr_cast]
  have hqα : (q : ℝ) * α = (p : ℝ) * (2 * Real.pi) := by
    rw [hα]
    field_simp [hq_ne]
  push_cast
  calc
    ((q : ℝ) * ((c / q : ℤ) : ℝ) + (r : ℝ)) * α
        = (r : ℝ) * α + ((c / q : ℤ) : ℝ) * ((q : ℝ) * α) := by ring
    _ = (r : ℝ) * α + (((c / q : ℤ) : ℝ) * (p : ℝ)) * (2 * Real.pi) := by rw [hqα]; ring

/-- For a rational angle $\alpha = (p / q) \cdot 2\pi$ with $q > 0$, any nonzero
$|\cos(b_{k, i})|$ is bounded below by `rationalCosMin α q`. -/
theorem rationalCosMin_le_abs_cos_dragonAngle {α : ℝ} {p q : ℕ} (hq : 0 < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) {k : ℕ} {i : Fin (2 ^ k)}
    (hcos : Real.cos (dragonAngle α k i) ≠ 0) :
    rationalCosMin α q ≤ |Real.cos (dragonAngle α k i)| := by
  obtain ⟨j, hj, m, hdeg⟩ := exists_mod_range_dragonAngle hq hα k i
  have hcos_eq : Real.cos (dragonAngle α k i) = Real.cos ((j : ℝ) * α) := by
    rw [hdeg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq] at hcos ⊢
  rw [rationalCosMin_def]
  have hjf : j ∈ (Finset.range q).filter fun r : ℕ ↦ Real.cos ((r : ℝ) * α) ≠ 0 :=
    Finset.mem_filter.mpr ⟨hj, hcos⟩
  have hs : ((Finset.range q).filter fun r : ℕ ↦ Real.cos ((r : ℝ) * α) ≠ 0).Nonempty := ⟨j, hjf⟩
  simp only [hs, ↓reduceDIte]
  exact Finset.inf'_le (fun r : ℕ ↦ |Real.cos ((r : ℝ) * α)|) hjf

/-- For a rational angle $\alpha = (p / q) \cdot 2\pi$ with $q > 0$, any nonzero
$|\sin(b_{k, i})|$ is bounded below by `rationalSinMin α q`. -/
theorem rationalSinMin_le_abs_sin_dragonAngle {α : ℝ} {p q : ℕ} (hq : 0 < q)
    (hα : α = (p : ℝ) / q * (2 * Real.pi)) {k : ℕ} {i : Fin (2 ^ k)}
    (hsin : Real.sin (dragonAngle α k i) ≠ 0) :
    rationalSinMin α q ≤ |Real.sin (dragonAngle α k i)| := by
  obtain ⟨j, hj, m, hdeg⟩ := exists_mod_range_dragonAngle hq hα k i
  have hsin_eq : Real.sin (dragonAngle α k i) = Real.sin ((j : ℝ) * α) := by
    rw [hdeg, Real.sin_add_int_mul_two_pi]
  rw [hsin_eq] at hsin ⊢
  rw [rationalSinMin_def]
  have hjf : j ∈ (Finset.range q).filter fun r : ℕ ↦ Real.sin ((r : ℝ) * α) ≠ 0 :=
    Finset.mem_filter.mpr ⟨hj, hsin⟩
  have hs : ((Finset.range q).filter fun r : ℕ ↦ Real.sin ((r : ℝ) * α) ≠ 0).Nonempty := ⟨j, hjf⟩
  simp only [hs, ↓reduceDIte]
  exact Finset.inf'_le (fun r : ℕ ↦ |Real.sin ((r : ℝ) * α)|) hjf

end NonDegenerateCounts

end Papers.arxiv_2506_05541
