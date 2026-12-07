module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449v1, https://arxiv.org/abs/2506.10449v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10449.Basic

/-!
# Score Confidence Set, Quadratic Forms, and Infinite-Diameter Characterization

This module formalizes Section 3 of Ezequiel Smucler,
Ludovico Lanni, and David Masip, *"A note on the properties of the confidence set for the local
average treatment effect obtained by inverting the score test"* (`arXiv:2506.10449`):

* Empirical mean operator `empiricalMean`, score test statistic `scoreStat` (`S_n(\theta)`),
  score confidence set `scoreConfSet` (`C_n`), quadratic coefficients `quadA`, `quadB`, `quadC`,
  discriminant `quadDisc`, quadratic roots `quadRoot1` and `quadRoot2`, and first-stage test
  statistic `firstStageStat` (`D_n(\theta)`).
* Exact equivalence `mem_scoreConfSet_iff_quad_le` between `|S_n(\theta)| ≤ z` and the quadratic
  inequality `a \theta^2 + b \theta + c ≤ 0`, including the degenerate zero-variance case.
* Complete seven-case geometric classification `scoreConfSet_seven_forms` (`Proposition 1`)
  together with individual branch theorems and the explicit
  counterexample `prop1_case6_counterexample` showing that when `\Delta = 0` and `a < 0`,
  `C_n = \mathbb{R}` rather than the singleton `\{-b / (2a)\}`.
* Unboundedness (infinite-diameter) equivalence `not_isBounded_scoreConfSet_iff_quadA_le_zero` and
  `quadA_le_zero_iff_firstStageStat_le` (`¬ Bornology.IsBounded C_n ↔ a ≤ 0 ↔ D_n(0) ≤ z^2`).

## Main declarations

* `Papers.arxiv_2506_10449.empiricalMean`, `Papers.arxiv_2506_10449.scoreStat`,
  `Papers.arxiv_2506_10449.scoreConfSet`.
* `Papers.arxiv_2506_10449.quadA`, `Papers.arxiv_2506_10449.quadB`,
  `Papers.arxiv_2506_10449.quadC`, `Papers.arxiv_2506_10449.quadDisc`,
  `Papers.arxiv_2506_10449.quadRoot1`, `Papers.arxiv_2506_10449.quadRoot2`,
  `Papers.arxiv_2506_10449.firstStageStat`.
* `Papers.arxiv_2506_10449.mem_scoreConfSet_iff_quad_le`,
  `Papers.arxiv_2506_10449.scoreConfSet_seven_forms`,
  `Papers.arxiv_2506_10449.prop1_case6_counterexample`,
  `Papers.arxiv_2506_10449.not_isBounded_scoreConfSet_iff_quadA_le_zero`,
  `Papers.arxiv_2506_10449.quadA_le_zero_iff_firstStageStat_le`.

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Lines 120–124 (`C_n` and `S_n(\theta)`): `scoreStat`, `scoreConfSet`.
  * Lines 133–142 (`a\theta^2 + b\theta + c ≤ 0`, `\Delta`, `r_1`, `r_2`): `quadA`, `quadB`,
    `quadC`, `quadDisc`, `quadRoot1`, `quadRoot2`, `mem_scoreConfSet_iff_quad_le`.
  * Proposition 1 (lines 143–154): `scoreConfSet_seven_forms`,
    the seven case theorems `scoreConfSet_eq_*`, and `prop1_case6_counterexample`.
  * Lines 155–158 (`D_n(\theta)` and infinite-diameter criterion): `firstStageStat`,
    `not_isBounded_scoreConfSet_iff_quadA_le_zero`, `quadA_le_zero_iff_firstStageStat_le`.

## Formalization notes

In Proposition 1, item 6 (`scoreconfidence.tex`, line 151), the printed statement writes that
`\Delta = 0` and `a \neq 0` implies `C_n = \{-b / (2a)\}`. That conclusion holds when
`a > 0` (`scoreConfSet_eq_singleton_of_disc_eq_zero_a_pos`), whereas when `\Delta = 0` and `a < 0`
the quadratic is everywhere nonpositive and `C_n = \mathbb{R}`
(`scoreConfSet_eq_univ_of_disc_eq_zero_a_neg`), witnessed explicitly by
`prop1_case6_counterexample`. See `Papers/arxiv_2506_10449/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2506_10449

/-! ### Empirical Mean, Score Statistic, and Quadratic Coefficients -/

section ScoreConfidenceDefs

/-- Empirical mean operator $\mathbb{P}_n f = \frac{1}{n} \sum_{i=1}^n f(O_i)$. -/
noncomputable def empiricalMean {α : Type*} (n : ℕ) (O : Fin n → α) (f : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (O i)

/-- Definitional equality for `empiricalMean`. -/
theorem empiricalMean_def {α : Type*} (n : ℕ) (O : Fin n → α) (f : α → ℝ) :
    empiricalMean n O f = (n : ℝ)⁻¹ * ∑ i : Fin n, f (O i) := by rfl

variable {𝒳 : Type*}

/-- Score test statistic
$S_n(\theta) =
\frac{\sqrt{n}\,\mathbb{P}_n[\psi_{b,\widehat{\eta}} - \theta\psi_{a,\widehat{\eta}}]}
{\mathbb{P}_n^{1/2}\{\psi_{b,\widehat{\eta}} - \theta\psi_{a,\widehat{\eta}}\}^2}$
(line 122). -/
noncomputable def scoreStat (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt n * empiricalMean n O (fun o ↦ psiB m g o - θ * psiA m r o) /
    Real.sqrt (empiricalMean n O (fun o ↦ (psiB m g o - θ * psiA m r o) ^ 2))

/-- Definitional equality for `scoreStat`. -/
theorem scoreStat_def (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) (θ : ℝ) :
    scoreStat n O m r g θ =
      Real.sqrt n * empiricalMean n O (fun o ↦ psiB m g o - θ * psiA m r o) /
        Real.sqrt (empiricalMean n O (fun o ↦ (psiB m g o - θ * psiA m r o) ^ 2)) := by rfl

/-- Score confidence set $C_n = \{\theta \in \mathbb{R} : |S_n(\theta)| \le z\}$ (line 120). -/
noncomputable def scoreConfSet (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ)
    (z : ℝ) : Set ℝ :=
  {θ : ℝ | |scoreStat n O m r g θ| ≤ z}

/-- Definitional equality for `scoreConfSet`. -/
theorem scoreConfSet_def (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) (z : ℝ) :
    scoreConfSet n O m r g z = {θ : ℝ | |scoreStat n O m r g θ| ≤ z} := by rfl

/-- Membership characterization for `scoreConfSet`. -/
@[simp, grind =]
theorem mem_scoreConfSet_iff {n : ℕ} {O : Fin n → Obs 𝒳} {m r g : Bool → 𝒳 → ℝ}
    {z θ : ℝ} :
    θ ∈ scoreConfSet n O m r g z ↔ |scoreStat n O m r g θ| ≤ z := by exact Iff.rfl

/-- Leading quadratic coefficient
$a = n[\mathbb{P}_n \psi_{a,\widehat{\eta}}]^2 - z^2 \mathbb{P}_n[\psi_{a,\widehat{\eta}}]^2$
(line 136). -/
noncomputable def quadA (n : ℕ) (O : Fin n → Obs 𝒳) (m r : Bool → 𝒳 → ℝ) (z : ℝ) : ℝ :=
  (n : ℝ) * (empiricalMean n O (psiA m r)) ^ 2 -
    z ^ 2 * empiricalMean n O (fun o ↦ (psiA m r o) ^ 2)

/-- Definitional equality for `quadA`. -/
theorem quadA_def (n : ℕ) (O : Fin n → Obs 𝒳) (m r : Bool → 𝒳 → ℝ) (z : ℝ) :
    quadA n O m r z =
      (n : ℝ) * (empiricalMean n O (psiA m r)) ^ 2 -
        z ^ 2 * empiricalMean n O (fun o ↦ (psiA m r o) ^ 2) := by rfl

/-- Linear quadratic coefficient
$b = -2n\mathbb{P}_n\psi_{a,\widehat{\eta}}\mathbb{P}_n\psi_{b,\widehat{\eta}} +
2z^2\mathbb{P}_n[\psi_{a,\widehat{\eta}}\psi_{b,\widehat{\eta}}]$
(line 138). -/
noncomputable def quadB (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) (z : ℝ) : ℝ :=
  -2 * (n : ℝ) * empiricalMean n O (psiA m r) * empiricalMean n O (psiB m g) +
    2 * z ^ 2 * empiricalMean n O (fun o ↦ psiA m r o * psiB m g o)

/-- Definitional equality for `quadB`. -/
theorem quadB_def (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) (z : ℝ) :
    quadB n O m r g z =
      -2 * (n : ℝ) * empiricalMean n O (psiA m r) * empiricalMean n O (psiB m g) +
        2 * z ^ 2 * empiricalMean n O (fun o ↦ psiA m r o * psiB m g o) := by rfl

/-- Constant quadratic coefficient
$c = n[\mathbb{P}_n \psi_{b,\widehat{\eta}}]^2 - z^2 \mathbb{P}_n[\psi_{b,\widehat{\eta}}]^2$
(line 139). -/
noncomputable def quadC (n : ℕ) (O : Fin n → Obs 𝒳) (m g : Bool → 𝒳 → ℝ) (z : ℝ) : ℝ :=
  (n : ℝ) * (empiricalMean n O (psiB m g)) ^ 2 -
    z ^ 2 * empiricalMean n O (fun o ↦ (psiB m g o) ^ 2)

/-- Definitional equality for `quadC`. -/
theorem quadC_def (n : ℕ) (O : Fin n → Obs 𝒳) (m g : Bool → 𝒳 → ℝ) (z : ℝ) :
    quadC n O m g z =
      (n : ℝ) * (empiricalMean n O (psiB m g)) ^ 2 -
        z ^ 2 * empiricalMean n O (fun o ↦ (psiB m g o) ^ 2) := by rfl

/-- Quadratic discriminant $\Delta = b^2 - 4ac$ (line 142). -/
def quadDisc (a b c : ℝ) : ℝ := b ^ 2 - 4 * a * c

/-- Definitional equality for `quadDisc`. -/
theorem quadDisc_def (a b c : ℝ) : quadDisc a b c = b ^ 2 - 4 * a * c := by rfl

/-- First quadratic root $r_1 = (-b - \sqrt{\Delta}) / (2a)$ (line 142). -/
noncomputable def quadRoot1 (a b c : ℝ) : ℝ := (-b - Real.sqrt (quadDisc a b c)) / (2 * a)

/-- Definitional equality for `quadRoot1`. -/
theorem quadRoot1_def (a b c : ℝ) :
    quadRoot1 a b c = (-b - Real.sqrt (quadDisc a b c)) / (2 * a) := by rfl

/-- Second quadratic root $r_2 = (-b + \sqrt{\Delta}) / (2a)$ (line 142). -/
noncomputable def quadRoot2 (a b c : ℝ) : ℝ := (-b + Real.sqrt (quadDisc a b c)) / (2 * a)

/-- Definitional equality for `quadRoot2`. -/
theorem quadRoot2_def (a b c : ℝ) :
    quadRoot2 a b c = (-b + Real.sqrt (quadDisc a b c)) / (2 * a) := by rfl

/-- First-stage test statistic
$D_n(\theta) = \frac{n[\mathbb{P}_n \psi_{a,\widehat{\eta}} - \theta]^2}
{\mathbb{P}_n[\psi_{a,\widehat{\eta}} - \theta]^2}$
(line 157). -/
noncomputable def firstStageStat (n : ℕ) (O : Fin n → Obs 𝒳) (m r : Bool → 𝒳 → ℝ)
    (θ : ℝ) : ℝ :=
  (n : ℝ) * (empiricalMean n O (psiA m r) - θ) ^ 2 /
    empiricalMean n O (fun o ↦ (psiA m r o - θ) ^ 2)

/-- Definitional equality for `firstStageStat`. -/
theorem firstStageStat_def (n : ℕ) (O : Fin n → Obs 𝒳) (m r : Bool → 𝒳 → ℝ) (θ : ℝ) :
    firstStageStat n O m r θ =
      (n : ℝ) * (empiricalMean n O (psiA m r) - θ) ^ 2 /
        empiricalMean n O (fun o ↦ (psiA m r o - θ) ^ 2) := by rfl

end ScoreConfidenceDefs

/-! ### Quadratic Inequality Equivalence and Proposition 1 -/

section QuadraticClassification

private theorem empiricalMean_nonneg_of_nonneg {α : Type*} (n : ℕ) (O : Fin n → α)
    {f : α → ℝ} (hf : ∀ i, 0 ≤ f (O i)) : 0 ≤ empiricalMean n O f := by
  dsimp [empiricalMean]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hf i)

private theorem empiricalMean_eq_zero_iff_of_nonneg {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → α) {f : α → ℝ} (hf : ∀ i, 0 ≤ f (O i)) :
    empiricalMean n O f = 0 ↔ ∀ i : Fin n, f (O i) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  dsimp [empiricalMean]
  rw [mul_eq_zero, inv_eq_zero, or_iff_right hn_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i]
  simp

private theorem quad_expand {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) (z θ : ℝ) :
    quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z =
      (n : ℝ) * (empiricalMean n O (fun o ↦ psiB m g o - θ * psiA m r o)) ^ 2 -
        z ^ 2 * empiricalMean n O (fun o ↦ (psiB m g o - θ * psiA m r o) ^ 2) := by
  dsimp [quadA, quadB, quadC, empiricalMean]
  have h1 : ∑ i : Fin n, (psiB m g (O i) - θ * psiA m r (O i)) =
      (∑ i : Fin n, psiB m g (O i)) - θ * ∑ i : Fin n, psiA m r (O i) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 : ∑ i : Fin n, (psiB m g (O i) - θ * psiA m r (O i)) ^ 2 =
      (∑ i : Fin n, (psiB m g (O i)) ^ 2) - 2 * θ * (∑ i : Fin n, psiA m r (O i) * psiB m g (O i)) +
        θ ^ 2 * ∑ i : Fin n, (psiA m r (O i)) ^ 2 := by
    have hpt (i : Fin n) : (psiB m g (O i) - θ * psiA m r (O i)) ^ 2 =
        (psiB m g (O i)) ^ 2 - 2 * θ * (psiA m r (O i) * psiB m g (O i)) +
          θ ^ 2 * (psiA m r (O i)) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1, h2]
  ring

/-- Equivalence between $|S_n(\theta)| \le z$ and the quadratic inequality
$a\theta^2 + b\theta + c \le 0$ for $n \ge 1$ and $z \ge 0$ (line 133). -/
theorem mem_scoreConfSet_iff_quad_le {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z) (θ : ℝ) :
    θ ∈ scoreConfSet n O m r g z ↔
      quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0 := by
  rw [mem_scoreConfSet_iff, scoreStat_def, quad_expand]
  let N := empiricalMean n O (fun o ↦ psiB m g o - θ * psiA m r o)
  let D := empiricalMean n O (fun o ↦ (psiB m g o - θ * psiA m r o) ^ 2)
  have hD_nn : 0 ≤ D := empiricalMean_nonneg_of_nonneg n O fun _ ↦ sq_nonneg _
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hN0 : N = 0 := by
      have hall := (empiricalMean_eq_zero_iff_of_nonneg hn O fun _ ↦ sq_nonneg _).mp hD0.symm
      dsimp [N, empiricalMean]
      have hsum : ∑ i : Fin n, (psiB m g (O i) - θ * psiA m r (O i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ sq_eq_zero_iff.mp (hall i)
      rw [hsum, mul_zero]
    simp [N, D, ← hD0, hN0, hz]
  · have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    constructor
    · intro h
      have hsq : (Real.sqrt n * N) ^ 2 ≤ (z * Real.sqrt D) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rwa [abs_of_nonneg (mul_nonneg hz (Real.sqrt_nonneg D))]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow,
        Real.sq_sqrt hD_nn] at hsq
      linarith
    · intro h
      have hsq : (Real.sqrt n * N) ^ 2 ≤ (z * Real.sqrt D) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt hD_nn]
        linarith
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (mul_nonneg hz (Real.sqrt_nonneg D))] at habs

private theorem quad_factor {a b c θ : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ quadDisc a b c) :
    a * θ ^ 2 + b * θ + c = a * (θ - quadRoot1 a b c) * (θ - quadRoot2 a b c) := by
  dsimp [quadRoot1, quadRoot2]
  have hsq : Real.sqrt (quadDisc a b c) ^ 2 = quadDisc a b c := Real.sq_sqrt hΔ
  dsimp [quadDisc] at hsq ⊢
  field_simp [ha]
  ring_nf
  have hsq' : Real.sqrt (-(a * c * 4) + b ^ 2) ^ 2 = -(a * c * 4) + b ^ 2 := by
    rw [show -(a * c * 4) + b ^ 2 = b ^ 2 - 4 * a * c by ring]; exact hsq
  rw [hsq']
  ring

private theorem quad_complete_square {a b c θ : ℝ} (ha : a ≠ 0) :
    a * θ ^ 2 + b * θ + c = (4 * a * θ + 2 * b) ^ 2 / (16 * a) - quadDisc a b c / (4 * a) := by
  dsimp [quadDisc]
  field_simp [ha]
  ring

private theorem quadSet_eq_Icc_of_disc_pos_a_pos {a b c : ℝ}
    (hΔ : 0 < quadDisc a b c) (ha : 0 < a) :
    {θ : ℝ | a * θ ^ 2 + b * θ + c ≤ 0} = Set.Icc (quadRoot1 a b c) (quadRoot2 a b c) := by
  have hsqrt_pos : 0 < Real.sqrt (quadDisc a b c) := Real.sqrt_pos.mpr hΔ
  have hr_lt : quadRoot1 a b c < quadRoot2 a b c := by
    dsimp [quadRoot1, quadRoot2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [quad_factor ha.ne' hΔ.le, mul_assoc, mul_nonpos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨ha_le, _⟩)
    · have hprod : (θ - quadRoot1 a b c) * (θ - quadRoot2 a b c) ≤ 0 := h2
      rcases mul_nonpos_iff.mp hprod with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨ha.le, mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩

private theorem quadSet_eq_Iic_union_Ici_of_disc_pos_a_neg {a b c : ℝ}
    (hΔ : 0 < quadDisc a b c) (ha : a < 0) :
    {θ : ℝ | a * θ ^ 2 + b * θ + c ≤ 0} =
      Set.Iic (quadRoot2 a b c) ∪ Set.Ici (quadRoot1 a b c) := by
  have hsqrt_pos : 0 < Real.sqrt (quadDisc a b c) := Real.sqrt_pos.mpr hΔ
  have hr_lt : quadRoot2 a b c < quadRoot1 a b c := by
    dsimp [quadRoot1, quadRoot2]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr (by linarith))
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
  rw [quad_factor ha.ne hΔ.le, mul_assoc, mul_nonpos_iff]
  constructor
  · rintro (⟨ha_ge, _⟩ | ⟨_, h2⟩)
    · linarith
    · rcases mul_nonneg_iff.mp h2 with ⟨h1, _⟩ | ⟨_, h2'⟩
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  · rintro (h2 | h1)
    · exact Or.inr ⟨ha.le, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
    · exact Or.inr ⟨ha.le, mul_nonneg (by linarith) (by linarith)⟩

private theorem quadSet_eq_empty_of_disc_neg_a_pos {a b c : ℝ}
    (hΔ : quadDisc a b c < 0) (ha : 0 < a) :
    {θ : ℝ | a * θ ^ 2 + b * θ + c ≤ 0} = ∅ := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  rw [quad_complete_square ha.ne']
  have h1 : 0 ≤ (4 * a * θ + 2 * b) ^ 2 / (16 * a) := div_nonneg (sq_nonneg _) (by positivity)
  have h2 : quadDisc a b c / (4 * a) < 0 := div_neg_of_neg_of_pos hΔ (by positivity)
  linarith

private theorem quadSet_eq_univ_of_disc_neg_a_neg {a b c : ℝ}
    (hΔ : quadDisc a b c < 0) (ha : a < 0) :
    {θ : ℝ | a * θ ^ 2 + b * θ + c ≤ 0} = Set.univ := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [quad_complete_square ha.ne]
  have h1 : (4 * a * θ + 2 * b) ^ 2 / (16 * a) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have h2 : 0 < quadDisc a b c / (4 * a) := div_pos_of_neg_of_neg hΔ (by linarith)
  linarith

private theorem quadSet_eq_singleton_of_disc_eq_zero_a_pos {a b c : ℝ}
    (hΔ : quadDisc a b c = 0) (ha : 0 < a) :
    {θ : ℝ | a * θ ^ 2 + b * θ + c ≤ 0} = {-b / (2 * a)} := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [quad_complete_square ha.ne', hΔ, zero_div, sub_zero]
  constructor
  · intro hle
    have h1 : 0 ≤ (4 * a * θ + 2 * b) ^ 2 / (16 * a) := div_nonneg (sq_nonneg _) (by positivity)
    have heq0 : (4 * a * θ + 2 * b) ^ 2 / (16 * a) = 0 := le_antisymm hle h1
    rw [div_eq_zero_iff, sq_eq_zero_iff] at heq0
    rcases heq0 with hlin | h16
    · rw [eq_div_iff (mul_ne_zero two_ne_zero ha.ne')]; linarith
    · linarith
  · rintro rfl
    have hlin : 4 * a * (-b / (2 * a)) + 2 * b = 0 := by field_simp [ha.ne']; ring
    rw [hlin]; simp

private theorem quadSet_eq_univ_of_disc_eq_zero_a_neg {a b c : ℝ}
    (hΔ : quadDisc a b c = 0) (ha : a < 0) :
    {θ : ℝ | a * θ ^ 2 + b * θ + c ≤ 0} = Set.univ := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [quad_complete_square ha.ne, hΔ, zero_div, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)

/-- **Proposition 1, Case 1**: if $\Delta > 0$ and $a > 0$, then
$C_n = [r_1, r_2]$. -/
theorem scoreConfSet_eq_Icc_of_disc_pos_a_pos {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : 0 < quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z))
    (ha : 0 < quadA n O m r z) :
    scoreConfSet n O m r g z =
      Set.Icc (quadRoot1 (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z))
        (quadRoot2 (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z)) := by
  have heq : scoreConfSet n O m r g z =
      {θ : ℝ | quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0} := by
    ext θ; exact mem_scoreConfSet_iff_quad_le hn O m r g hz θ
  rw [heq]; exact quadSet_eq_Icc_of_disc_pos_a_pos hΔ ha

/-- **Proposition 1, Case 2**: if $\Delta > 0$ and $a < 0$, then
$C_n = (-\infty, r_2] \cup [r_1, \infty)$. -/
theorem scoreConfSet_eq_Iic_union_Ici_of_disc_pos_a_neg {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : 0 < quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z))
    (ha : quadA n O m r z < 0) :
    scoreConfSet n O m r g z =
      Set.Iic (quadRoot2 (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z)) ∪
        Set.Ici (quadRoot1 (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z)) := by
  have heq : scoreConfSet n O m r g z =
      {θ : ℝ | quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0} := by
    ext θ; exact mem_scoreConfSet_iff_quad_le hn O m r g hz θ
  rw [heq]; exact quadSet_eq_Iic_union_Ici_of_disc_pos_a_neg hΔ ha

/-- **Proposition 1, Case 3**: if $\Delta < 0$ and $a > 0$, then
$C_n = \emptyset$. -/
theorem scoreConfSet_eq_empty_of_disc_neg_a_pos {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) < 0)
    (ha : 0 < quadA n O m r z) :
    scoreConfSet n O m r g z = ∅ := by
  have heq : scoreConfSet n O m r g z =
      {θ : ℝ | quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0} := by
    ext θ; exact mem_scoreConfSet_iff_quad_le hn O m r g hz θ
  rw [heq]; exact quadSet_eq_empty_of_disc_neg_a_pos hΔ ha

/-- **Proposition 1, Case 4**: if $\Delta < 0$ and $a < 0$, then
$C_n = \mathbb{R}$. -/
theorem scoreConfSet_eq_univ_of_disc_neg_a_neg {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) < 0)
    (ha : quadA n O m r z < 0) :
    scoreConfSet n O m r g z = Set.univ := by
  have heq : scoreConfSet n O m r g z =
      {θ : ℝ | quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0} := by
    ext θ; exact mem_scoreConfSet_iff_quad_le hn O m r g hz θ
  rw [heq]; exact quadSet_eq_univ_of_disc_neg_a_neg hΔ ha

/-- **Proposition 1, Case 5**: if $\Delta \neq 0$ and $a = 0$, then
either $b > 0$ and $C_n = (-\infty, -c/b]$, or $b < 0$ and $C_n = [-c/b, \infty)$. -/
theorem scoreConfSet_eq_ray_of_disc_ne_zero_a_eq_zero {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) ≠ 0)
    (ha : quadA n O m r z = 0) :
    (0 < quadB n O m r g z ∧
      scoreConfSet n O m r g z = Set.Iic (-quadC n O m g z / quadB n O m r g z)) ∨
    (quadB n O m r g z < 0 ∧
      scoreConfSet n O m r g z = Set.Ici (-quadC n O m g z / quadB n O m r g z)) := by
  have hb_ne : quadB n O m r g z ≠ 0 := by
    intro hb0
    apply hΔ
    rw [quadDisc_def, ha, hb0]
    ring
  rcases hb_ne.lt_or_gt with hb | hb
  · refine Or.inr ⟨hb, ?_⟩
    ext θ
    rw [mem_scoreConfSet_iff_quad_le hn O m r g hz θ, ha, Set.mem_Ici]
    simp only [zero_mul, zero_add]
    rw [div_le_iff_of_neg hb]
    constructor <;> intro h <;> linarith
  · refine Or.inl ⟨hb, ?_⟩
    ext θ
    rw [mem_scoreConfSet_iff_quad_le hn O m r g hz θ, ha, Set.mem_Iic]
    simp only [zero_mul, zero_add]
    rw [le_div_iff₀ hb]
    constructor <;> intro h <;> linarith

/-- **Proposition 1, Case 6a**: if $\Delta = 0$ and $a > 0$, then
$C_n = \{-b / (2a)\}$. -/
theorem scoreConfSet_eq_singleton_of_disc_eq_zero_a_pos {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) = 0)
    (ha : 0 < quadA n O m r z) :
    scoreConfSet n O m r g z = {-quadB n O m r g z / (2 * quadA n O m r z)} := by
  have heq : scoreConfSet n O m r g z =
      {θ : ℝ | quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0} := by
    ext θ; exact mem_scoreConfSet_iff_quad_le hn O m r g hz θ
  rw [heq]; exact quadSet_eq_singleton_of_disc_eq_zero_a_pos hΔ ha

/-- **Proposition 1, Case 6b**: if $\Delta = 0$ and $a < 0$, then
$C_n = \mathbb{R}$. -/
theorem scoreConfSet_eq_univ_of_disc_eq_zero_a_neg {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) = 0)
    (ha : quadA n O m r z < 0) :
    scoreConfSet n O m r g z = Set.univ := by
  have heq : scoreConfSet n O m r g z =
      {θ : ℝ | quadA n O m r z * θ ^ 2 + quadB n O m r g z * θ + quadC n O m g z ≤ 0} := by
    ext θ; exact mem_scoreConfSet_iff_quad_le hn O m r g hz θ
  rw [heq]; exact quadSet_eq_univ_of_disc_eq_zero_a_neg hΔ ha

/-- **Proposition 1, Case 7**: if $\Delta = 0$ and $a = 0$, then
$C_n = \mathbb{R}$ if $c \le 0$ and $C_n = \emptyset$ if $c > 0$. -/
theorem scoreConfSet_eq_of_disc_eq_zero_a_eq_zero {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hΔ : quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) = 0)
    (ha : quadA n O m r z = 0) :
    (quadC n O m g z ≤ 0 → scoreConfSet n O m r g z = Set.univ) ∧
    (0 < quadC n O m g z → scoreConfSet n O m r g z = ∅) := by
  have hb : quadB n O m r g z = 0 := by
    have h := hΔ
    rw [quadDisc_def, ha] at h
    ring_nf at h
    exact sq_eq_zero_iff.mp h
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · ext θ
    rw [mem_scoreConfSet_iff_quad_le hn O m r g hz θ, ha, hb]
    simp [hc]
  · ext θ
    rw [mem_scoreConfSet_iff_quad_le hn O m r g hz θ, ha, hb]
    simp [not_le_of_gt hc]

/-- **Proposition 1**: complete seven-branch geometric classification
of the score confidence set $C_n$ for any $n \ge 1$ and $z \ge 0$. -/
theorem scoreConfSet_seven_forms {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    let a := quadA n O m r z
    let b := quadB n O m r g z
    let c := quadC n O m g z
    let Δ := quadDisc a b c
    (0 < Δ ∧ 0 < a ∧ scoreConfSet n O m r g z = Set.Icc (quadRoot1 a b c) (quadRoot2 a b c)) ∨
    (0 < Δ ∧ a < 0 ∧ scoreConfSet n O m r g z =
      Set.Iic (quadRoot2 a b c) ∪ Set.Ici (quadRoot1 a b c)) ∨
    (Δ < 0 ∧ 0 < a ∧ scoreConfSet n O m r g z = ∅) ∨
    (Δ < 0 ∧ a < 0 ∧ scoreConfSet n O m r g z = Set.univ) ∨
    (Δ ≠ 0 ∧ a = 0 ∧
      ((0 < b ∧ scoreConfSet n O m r g z = Set.Iic (-c / b)) ∨
       (b < 0 ∧ scoreConfSet n O m r g z = Set.Ici (-c / b)))) ∨
    (Δ = 0 ∧ a ≠ 0 ∧
      ((0 < a ∧ scoreConfSet n O m r g z = {-b / (2 * a)}) ∨
       (a < 0 ∧ scoreConfSet n O m r g z = Set.univ))) ∨
    (Δ = 0 ∧ a = 0 ∧
      ((c ≤ 0 ∧ scoreConfSet n O m r g z = Set.univ) ∨
       (0 < c ∧ scoreConfSet n O m r g z = ∅))) := by
  intro a b c Δ
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hΔ_neg, ha_neg, scoreConfSet_eq_univ_of_disc_neg_a_neg hn O m r g hz hΔ_neg ha_neg⟩)))
    · exfalso
      have h : Δ = b ^ 2 := by dsimp [Δ, quadDisc]; rw [ha_zero]; ring
      linarith [sq_nonneg b]
    · exact Or.inr (Or.inr (Or.inl
        ⟨hΔ_neg, ha_pos, scoreConfSet_eq_empty_of_disc_neg_a_pos hn O m r g hz hΔ_neg ha_pos⟩))
  · by_cases ha_zero : a = 0
    · obtain ⟨h1, h2⟩ := scoreConfSet_eq_of_disc_eq_zero_a_eq_zero hn O m r g hz hΔ_zero ha_zero
      rcases le_or_gt c 0 with hc_le | hc_gt
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hΔ_zero, ha_zero, Or.inl ⟨hc_le, h1 hc_le⟩⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hΔ_zero, ha_zero, Or.inr ⟨hc_gt, h2 hc_gt⟩⟩)))))
    · rcases lt_trichotomy a 0 with ha_neg | ha_eq0 | ha_pos
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hΔ_zero, ha_zero, Or.inr
            ⟨ha_neg, scoreConfSet_eq_univ_of_disc_eq_zero_a_neg hn O m r g hz hΔ_zero ha_neg⟩⟩)))))
      · exact absurd ha_eq0 ha_zero
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hΔ_zero, ha_zero, Or.inl
            ⟨ha_pos,
              scoreConfSet_eq_singleton_of_disc_eq_zero_a_pos hn O m r g hz hΔ_zero ha_pos⟩⟩)))))
  · rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
    · exact Or.inr (Or.inl
        ⟨hΔ_pos, ha_neg,
          scoreConfSet_eq_Iic_union_Ici_of_disc_pos_a_neg hn O m r g hz hΔ_pos ha_neg⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hΔ_pos.ne', ha_zero,
          scoreConfSet_eq_ray_of_disc_ne_zero_a_eq_zero hn O m r g hz hΔ_pos.ne' ha_zero⟩))))
    · exact Or.inl
        ⟨hΔ_pos, ha_pos, scoreConfSet_eq_Icc_of_disc_pos_a_pos hn O m r g hz hΔ_pos ha_pos⟩

private lemma ennreal_four_inv_sum_unit :
    (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
  have h1 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [add_assoc (4⁻¹ + 4⁻¹), h1, ← two_mul,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma integrable_fourPointUnit (p00 p10 p01 p11 : Obs Unit) (f : Obs Unit → ℝ) :
    Integrable f
      (((4⁻¹ : ℝ≥0∞) • Measure.dirac p00 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p10) +
       ((4⁻¹ : ℝ≥0∞) • Measure.dirac p01 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p11)) := by
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  exact (((integrable_dirac (by norm_num)).smul_measure h4).add_measure
    ((integrable_dirac (by norm_num)).smul_measure h4)).add_measure
    (((integrable_dirac (by norm_num)).smul_measure h4).add_measure
      ((integrable_dirac (by norm_num)).smul_measure h4))

private lemma integral_fourPointUnit (p00 p10 p01 p11 : Obs Unit) (f : Obs Unit → ℝ) :
    ∫ o, f o ∂(((4⁻¹ : ℝ≥0∞) • Measure.dirac p00 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p10) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac p01 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p11)) =
      (f p00 + f p10 + f p01 + f p11) / 4 := by
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hd (p : Obs Unit) : Integrable f ((4⁻¹ : ℝ≥0∞) • Measure.dirac p) :=
    (integrable_dirac (by norm_num)).smul_measure h4
  rw [integral_add_measure ((hd p00).add_measure (hd p10)) ((hd p01).add_measure (hd p11)),
    integral_add_measure (hd p00) (hd p10), integral_add_measure (hd p01) (hd p11)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

private lemma isTrueNuisance_fourPointUnit (P : Measure (Obs Unit)) [IsProbabilityMeasure P]
    (hP : P = ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, ()) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (0, true, false, ())) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, true, ()) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (0, true, true, ()))) :
    IsTrueNuisance P (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 0) := by
  classical
  have hint (f : Obs Unit → ℝ) : Integrable f P := hP ▸ integrable_fourPointUnit _ _ _ _ f
  rw [isTrueNuisance_iff]
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointUnit, integral_fourPointUnit]
    simp only [Set.indicator_apply, Set.mem_preimage, covariate_mk, instrument_false,
      instrument_true]
    by_cases hu : () ∈ t <;> simp [hu]
    norm_num
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointUnit, integral_fourPointUnit]
    simp only [Set.indicator_apply, Set.mem_preimage, treatment_false, treatment_true]
    by_cases hf : (false, ()) ∈ t <;> by_cases ht : (true, ()) ∈ t <;> simp [hf, ht] <;> norm_num
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointUnit, integral_fourPointUnit]
    simp only [Set.indicator_apply, Set.mem_preimage, outcome_mk]

/-- Counterexample to the printed statement of **Proposition 1, item 6**, which asserts that
$\Delta = 0$ and $a \neq 0$ implies
$C_n = \{-b / (2a)\}$: for an explicit discrete probability law $P$ on `Obs Unit` with true
nuisances $(m, r, g)$ and a two-point sample $O$, every $z > 0$ yields $\Delta = 0$ and
$a = -z^2 < 0$, so $C_n = \mathbb{R} \neq \{-b / (2a)\}$. -/
theorem prop1_case6_counterexample :
    ∃ (P : Measure (Obs Unit)) (_ : IsProbabilityMeasure P)
      (m r g : Bool → Unit → ℝ) (O : Fin 2 → Obs Unit),
      IsTrueNuisance P m r g ∧
      ∀ z : ℝ, 0 < z →
        quadDisc (quadA 2 O m r z) (quadB 2 O m r g z) (quadC 2 O m g z) = 0 ∧
        quadA 2 O m r z < 0 ∧
        quadA 2 O m r z ≠ 0 ∧
        scoreConfSet 2 O m r g z = Set.univ ∧
        scoreConfSet 2 O m r g z ≠ {-quadB 2 O m r g z / (2 * quadA 2 O m r z)} := by
  let P : Measure (Obs Unit) :=
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, ()) +
     (4⁻¹ : ℝ≥0∞) • Measure.dirac (0, true, false, ())) +
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, true, ()) +
     (4⁻¹ : ℝ≥0∞) • Measure.dirac (0, true, true, ()))
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← add_assoc]
    exact ennreal_four_inv_sum_unit⟩
  let m : Bool → Unit → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool → Unit → ℝ := fun _ _ ↦ 1 / 2
  let g : Bool → Unit → ℝ := fun _ _ ↦ 0
  let O : Fin 2 → Obs Unit := ![(0, true, true, ()), (0, false, true, ())]
  refine ⟨P, hP_prob, m, r, g, O, isTrueNuisance_fourPointUnit P rfl, fun z hz ↦ ?_⟩
  have hA : quadA 2 O m r z = -(z ^ 2) := by
    rw [quadA_def, empiricalMean_def, empiricalMean_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one, psiA_apply, m, r, Bool.false_eq_true,
      ↓reduceIte]
    ring
  have hB : quadB 2 O m r g z = 0 := by
    rw [quadB_def, empiricalMean_def, empiricalMean_def, empiricalMean_def,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one, psiA_apply, psiB_apply, m, r, g,
      ↓reduceIte]
    ring
  have hC : quadC 2 O m g z = 0 := by
    rw [quadC_def, empiricalMean_def, empiricalMean_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one, psiB_apply, m, g, ↓reduceIte]
    ring
  have hΔ : quadDisc (quadA 2 O m r z) (quadB 2 O m r g z) (quadC 2 O m g z) = 0 := by
    rw [quadDisc_def, hA, hB, hC]
    ring
  have ha_neg : quadA 2 O m r z < 0 := by
    rw [hA]
    linarith [sq_pos_of_pos hz]
  have hC_univ : scoreConfSet 2 O m r g z = Set.univ :=
    scoreConfSet_eq_univ_of_disc_eq_zero_a_neg (by norm_num) O m r g hz.le hΔ ha_neg
  refine ⟨hΔ, ha_neg, ha_neg.ne, hC_univ, ?_⟩
  intro heq
  rw [hC_univ] at heq
  have hmem : -quadB 2 O m r g z / (2 * quadA 2 O m r z) + 1 ∈
      ({-quadB 2 O m r g z / (2 * quadA 2 O m r z)} : Set ℝ) := by
    rw [← heq]
    trivial
  rw [Set.mem_singleton_iff] at hmem
  linarith

end QuadraticClassification

/-! ### Infinite-Diameter Equivalence (Lines 155–158) -/

section InfiniteDiameter

private lemma not_isBounded_Ici_real (c : ℝ) : ¬ Bornology.IsBounded (Set.Ici c) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hmem : max c (max R 0 + 1) ∈ Set.Ici c := le_max_left _ _
  have hle := hR _ hmem
  rw [Real.norm_eq_abs] at hle
  linarith [le_abs_self (max c (max R 0 + 1)), le_max_right c (max R 0 + 1),
    le_max_left R 0, le_max_right R 0]

private lemma not_isBounded_Iic_real (c : ℝ) : ¬ Bornology.IsBounded (Set.Iic c) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hmem : min c (-(max R 0 + 1)) ∈ Set.Iic c := min_le_left _ _
  have hle := hR _ hmem
  rw [Real.norm_eq_abs] at hle
  linarith [neg_le_abs (min c (-(max R 0 + 1))), min_le_right c (-(max R 0 + 1)),
    le_max_left R 0, le_max_right R 0]

private lemma not_isBounded_univ_real : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := fun hbdd ↦
  not_isBounded_Ici_real 0 (hbdd.subset (Set.subset_univ _))

/-- Excluding the degenerate empty case $a = b = 0$ and $c > 0$, the score confidence set $C_n$
is unbounded (has infinite diameter) if and only if $a \le 0$ (line 156). -/
theorem not_isBounded_scoreConfSet_iff_quadA_le_zero {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hnondeg : ¬ (quadA n O m r z = 0 ∧ quadB n O m r g z = 0 ∧ 0 < quadC n O m g z)) :
    ¬ Bornology.IsBounded (scoreConfSet n O m r g z) ↔ quadA n O m r z ≤ 0 := by
  rcases scoreConfSet_seven_forms hn O m r g hz with
    ⟨_, ha_pos, hC⟩ | ⟨_, ha_neg, hC⟩ | ⟨_, ha_pos, hC⟩ | ⟨_, ha_neg, hC⟩ |
    ⟨_, ha_zero, hray⟩ | ⟨_, _, hdeg⟩ | ⟨_, ha_zero, hconst⟩
  · rw [hC]
    exact ⟨fun h ↦ absurd (Metric.isBounded_Icc _ _) h, fun h ↦ absurd h (not_le_of_gt ha_pos)⟩
  · rw [hC]
    refine ⟨fun _ ↦ ha_neg.le, fun _ hbdd ↦ ?_⟩
    exact absurd (hbdd.subset Set.subset_union_right) (not_isBounded_Ici_real _)
  · rw [hC]
    exact ⟨fun h ↦ absurd Bornology.isBounded_empty h, fun h ↦ absurd h (not_le_of_gt ha_pos)⟩
  · rw [hC]
    exact ⟨fun _ ↦ ha_neg.le, fun _ hbdd ↦ absurd hbdd not_isBounded_univ_real⟩
  · rcases hray with ⟨_, hC⟩ | ⟨_, hC⟩
    · rw [hC]
      exact ⟨fun _ ↦ ha_zero.le, fun _ hbdd ↦ absurd hbdd (not_isBounded_Iic_real _)⟩
    · rw [hC]
      exact ⟨fun _ ↦ ha_zero.le, fun _ hbdd ↦ absurd hbdd (not_isBounded_Ici_real _)⟩
  · rcases hdeg with ⟨ha_pos, hC⟩ | ⟨ha_neg, hC⟩
    · rw [hC]
      exact ⟨fun h ↦ absurd Bornology.isBounded_singleton h, fun h ↦ absurd h (not_le_of_gt ha_pos)⟩
    · rw [hC]
      exact ⟨fun _ ↦ ha_neg.le, fun _ hbdd ↦ absurd hbdd not_isBounded_univ_real⟩
  · rcases hconst with ⟨_, hC⟩ | ⟨hc_pos, hC⟩
    · rw [hC]
      exact ⟨fun _ ↦ ha_zero.le, fun _ hbdd ↦ absurd hbdd not_isBounded_univ_real⟩
    · exfalso
      have hb_zero : quadB n O m r g z = 0 := by
        by_contra hb_ne
        have hroot := mem_scoreConfSet_iff_quad_le hn O m r g hz
          ((-quadC n O m g z - 1) / quadB n O m r g z)
        rw [hC, Set.mem_empty_iff_false, false_iff, not_le, ha_zero] at hroot
        have hlin : quadB n O m r g z * ((-quadC n O m g z - 1) / quadB n O m r g z) =
            -quadC n O m g z - 1 := mul_div_cancel₀ _ hb_ne
        linarith
      exact hnondeg ⟨ha_zero, hb_zero, hc_pos⟩

/-- Equivalence $a \le 0 \iff D_n(0) \le z^2$ for $n \ge 1$ and $z \in \mathbb{R}$ (line 156). -/
theorem quadA_le_zero_iff_firstStageStat_le {𝒳 : Type*} {n : ℕ} (hn : 1 ≤ n)
    (O : Fin n → Obs 𝒳) (m r : Bool → 𝒳 → ℝ) (z : ℝ) :
    quadA n O m r z ≤ 0 ↔ firstStageStat n O m r 0 ≤ z ^ 2 := by
  rw [quadA_def, firstStageStat_def]
  simp only [sub_zero]
  let N := empiricalMean n O (psiA m r)
  let D := empiricalMean n O (fun o ↦ (psiA m r o) ^ 2)
  have hD_nn : 0 ≤ D := empiricalMean_nonneg_of_nonneg n O fun _ ↦ sq_nonneg _
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hN0 : N = 0 := by
      have hall := (empiricalMean_eq_zero_iff_of_nonneg hn O fun _ ↦ sq_nonneg _).mp hD0.symm
      dsimp [N, empiricalMean]
      have hsum : ∑ i : Fin n, psiA m r (O i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ sq_eq_zero_iff.mp (hall i)
      rw [hsum, mul_zero]
    simp [N, D, ← hD0, hN0, sq_nonneg z]
  · rw [div_le_iff₀ hD_pos]
    constructor <;> intro h <;> linarith

end InfiniteDiameter

end Papers.arxiv_2506_10449

end
