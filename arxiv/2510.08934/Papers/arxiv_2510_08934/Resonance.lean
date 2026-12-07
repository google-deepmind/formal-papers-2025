module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Rosko, "On the Golden Ratio and
   Stable Self-Application", arXiv:2510.08934 (v3), https://arxiv.org/abs/2510.08934v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.PurePeriodic
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Resonance, the Golden Ratio, and Hurwitz Extremality

Formalization of Section 2.1, Section 2.2, and the Fibonacci alignment identities illustrated in
Figure 1 (`content.tex:24–29`) and Figure 2 (`content.tex:263–272`) of Milan Rosko, *On the Golden
Ratio and Stable Self-Application* (`arXiv:2510.08934v3`).

## Main declarations

- `Papers.arxiv_2510_08934.scalingMap`: the proportional scaling map `m_ρ(x) = x / ρ`.
- `Papers.arxiv_2510_08934.ProportionalStep`: proportional transition `a →_ρ b` (`m_ρ(a) = b`).
- `Papers.arxiv_2510_08934.IsProportionalResonance`: two-step scale-invariant proportional
  resonance `a + b →_ρ a →_ρ b`.
- `Papers.arxiv_2510_08934.golden_resonance`: uniqueness of `ρ = Real.goldenRatio` for any
  positive magnitudes `a, b > 0` satisfying `a + b →_ρ a →_ρ b`.
- `Papers.arxiv_2510_08934.isProportionalResonance_goldenRatio`: converse realization for every
  `b > 0` with `a = Real.goldenRatio * b`.
- `Papers.arxiv_2510_08934.reciprocalUpdate`,
  `Papers.arxiv_2510_08934.reciprocalUpdate_eq_self_iff`,
  `Papers.arxiv_2510_08934.reciprocalUpdate_iterate_fib`,
  `Papers.arxiv_2510_08934.tendsto_reciprocalUpdate_iterate`: fixed-point uniqueness and
  Fibonacci-ratio iteration of `R(x) = 1 + 1 / x`.
- `Papers.arxiv_2510_08934.goldenRatio_continuedFraction_purely_periodic`,
  `Papers.arxiv_2510_08934.goldenRatio_cfPartQuot_eq_one`,
  `Papers.arxiv_2510_08934.hurwitz_irrational_approx`,
  `Papers.arxiv_2510_08934.goldenRatio_markovConstant`,
  `Papers.arxiv_2510_08934.markovConstant_le_goldenRatio`,
  `Papers.arxiv_2510_08934.goldenRatio_hurwitz_extremal`: pure periodicity `[1; 1, 1, ...]`,
  constant partial quotients equal to `1`, and Hurwitz/Markov approximation extremality of
  `Real.goldenRatio`.
- `Papers.arxiv_2510_08934.fibonacci_alignment_add`,
  `Papers.arxiv_2510_08934.fibonacci_alignment_sub`,
  `Papers.arxiv_2510_08934.fibonacci_alignment_concrete_witnesses`: Fibonacci annulus and
  iterant alignment identities (`F_n + F_{n+1} = F_{n+2}`, `F_{n+4} - F_{n+2} = F_{n+3}`, and
  concrete triples `{5, 8, 13}`, `{144, 233, 377}`).

## Source correspondence

- `content.tex`: Definition `Proportional resonance`,
  Proposition `Golden resonance`, reciprocal update `R(x) = 1 + 1 / x`.
- `content.tex`: Remark on Hurwitz's theorem and the
  continued fraction `[1; 1, 1, ...]`.
- `content.tex`: Fibonacci alignment identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_08934

open Filter Topology

/-! ### Proportional Scaling and Golden Resonance -/

/-- Proportional scaling morphism `m_ρ(x) = x / ρ`. -/
@[nolint defsWithUnderscore]
noncomputable def scalingMap (ρ x : ℝ) : ℝ := x / ρ

/-- Definitional unfolding of `scalingMap`. -/
theorem scalingMap_def (ρ x : ℝ) : scalingMap ρ x = x / ρ := by rfl

/-- Proportional transition relation `a →_ρ b`, defined by `m_ρ(a) = b`. -/
@[nolint defsWithUnderscore]
def ProportionalStep (ρ a b : ℝ) : Prop := scalingMap ρ a = b

/-- Definitional unfolding of `ProportionalStep`. -/
theorem proportionalStep_def (ρ a b : ℝ) : ProportionalStep ρ a b = (a / ρ = b) := by rfl

/-- Characterization of `ProportionalStep`. -/
@[simp]
theorem proportionalStep_iff (ρ a b : ℝ) : ProportionalStep ρ a b ↔ a / ρ = b := by rfl

/-- For positive `ρ` and `b`, `a →_ρ b` holds if and only if `a / b = ρ`. -/
theorem proportionalStep_iff_div_eq {ρ a b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) :
    ProportionalStep ρ a b ↔ a / b = ρ := by
  rw [proportionalStep_iff, div_eq_iff hρ.ne', div_eq_iff hb.ne']
  constructor <;> intro h <;> linarith

/-- Proportional detachment rule: from `a` and `a →_ρ b`, recover `b = m_ρ(a)`. -/
theorem proportionalStep_detachment {ρ a b : ℝ} (h : ProportionalStep ρ a b) :
    b = scalingMap ρ a :=
  h.symm

/-- Proportional resonance across adjacent scales: `a + b →_ρ a →_ρ b`. -/
@[nolint defsWithUnderscore]
def IsProportionalResonance (ρ a b : ℝ) : Prop :=
  ProportionalStep ρ (a + b) a ∧ ProportionalStep ρ a b

/-- Definitional unfolding of `IsProportionalResonance`. -/
theorem isProportionalResonance_def (ρ a b : ℝ) :
    IsProportionalResonance ρ a b = (ProportionalStep ρ (a + b) a ∧ ProportionalStep ρ a b) := by
  rfl

/-- Characterization of `IsProportionalResonance`. -/
@[simp]
theorem isProportionalResonance_iff (ρ a b : ℝ) :
    IsProportionalResonance ρ a b ↔ a + b = ρ * a ∧ a = ρ * b := by
  rw [isProportionalResonance_def, proportionalStep_iff, proportionalStep_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hρ : ρ = 0
    · simp only [hρ, div_zero] at h1 h2
      subst h1; subst h2
      simp
    · exact ⟨by linarith [(div_eq_iff hρ).mp h1], by linarith [(div_eq_iff hρ).mp h2]⟩
  · rintro ⟨h1, h2⟩
    by_cases hρ : ρ = 0
    · simp only [hρ, zero_mul] at h1 h2
      have hb : b = 0 := by linarith
      simp [hρ, h2, hb]
    · exact ⟨(div_eq_iff hρ).mpr (by linarith), (div_eq_iff hρ).mpr (by linarith)⟩

/-- **Golden resonance**: if `a > 0`, `b > 0`, `ρ > 0`, and `a + b →_ρ a →_ρ b`, then the unique
coherent ratio is `ρ = Real.goldenRatio = (1 + √5) / 2`. -/
theorem golden_resonance {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ)
    (hres : IsProportionalResonance ρ a b) : ρ = Real.goldenRatio := by
  have h1 : (a + b) / a = ρ := (proportionalStep_iff_div_eq hρ ha).mp hres.1
  have h2 : a / b = ρ := (proportionalStep_iff_div_eq hρ hb).mp hres.2
  have hrec : ρ = 1 + 1 / ρ := by
    calc
      ρ = (a + b) / a := h1.symm
      _ = 1 + b / a := by field_simp
      _ = 1 + 1 / (a / b) := by rw [one_div_div]
      _ = 1 + 1 / ρ := by rw [h2]
  have hquad : ρ ^ 2 = ρ + 1 := by
    calc
      ρ ^ 2 = ρ * ρ := sq ρ
      _ = ρ * (1 + 1 / ρ) := by nth_rw 2 [hrec]
      _ = ρ + 1 := by field_simp
  have hsq5 : (2 * ρ - 1) ^ 2 = 5 := by linarith [hquad]
  have hpos_step : 1 < ρ := by
    have : 1 < ρ ^ 2 := by linarith
    nlinarith
  have h2ρ : 0 ≤ 2 * ρ - 1 := by linarith
  have hsqrt : 2 * ρ - 1 = √5 := by
    rw [← Real.sqrt_sq h2ρ, hsq5]
  rw [Real.goldenRatio]
  linarith

/-- Stronger form of `golden_resonance`: positivity of `ρ` follows from `a, b > 0` and
`IsProportionalResonance ρ a b`. -/
theorem golden_resonance_of_pos_magnitudes {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hres : IsProportionalResonance ρ a b) : ρ = Real.goldenRatio := by
  have h2 : a / ρ = b := hres.2
  have hρ_ne : ρ ≠ 0 := by
    intro h0
    simp [h0] at h2
    linarith
  have hρ_pos : 0 < ρ := by
    by_contra! hle
    have hneg : a / ρ ≤ 0 := div_nonpos_of_nonneg_of_nonpos ha.le hle
    linarith
  exact golden_resonance ha hb hρ_pos hres

/-- Conversely, for every `b : ℝ`, `a = Real.goldenRatio * b` realizes a proportional resonance
`a + b →_φ a →_φ b`. -/
theorem isProportionalResonance_goldenRatio (b : ℝ) :
    IsProportionalResonance Real.goldenRatio (Real.goldenRatio * b) b := by
  rw [isProportionalResonance_iff]
  refine ⟨?_, rfl⟩
  have hsq := Real.goldenRatio_sq
  calc
    Real.goldenRatio * b + b = (Real.goldenRatio + 1) * b := by ring
    _ = Real.goldenRatio ^ 2 * b := by rw [← hsq]
    _ = Real.goldenRatio * (Real.goldenRatio * b) := by ring

/-- Non-vacuity witness for proportional resonance at `b = 1`, `a = Real.goldenRatio`. -/
theorem exists_golden_resonance_witness :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ IsProportionalResonance Real.goldenRatio a b :=
  ⟨Real.goldenRatio, 1, Real.goldenRatio_pos, zero_lt_one,
    by simpa using isProportionalResonance_goldenRatio 1⟩

/-! ### Reciprocal Update and Fibonacci Ratio Iteration -/

/-- The reciprocal update constructor `R(x) = 1 + 1 / x`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalUpdate (x : ℝ) : ℝ := 1 + 1 / x

/-- Definitional unfolding of `reciprocalUpdate`. -/
theorem reciprocalUpdate_def (x : ℝ) : reciprocalUpdate x = 1 + 1 / x := by rfl

/-- `Real.goldenRatio` is the unique positive fixed point of `reciprocalUpdate`. -/
theorem reciprocalUpdate_eq_self_iff {x : ℝ} (hx : 0 < x) :
    reciprocalUpdate x = x ↔ x = Real.goldenRatio := by
  constructor
  · intro hfix
    rw [reciprocalUpdate_def] at hfix
    have hquad : x ^ 2 = x + 1 := by
      calc
        x ^ 2 = x * x := sq x
        _ = x * (1 + 1 / x) := by nth_rw 2 [← hfix]
        _ = x + 1 := by field_simp
    have hsq5 : (2 * x - 1) ^ 2 = 5 := by linarith [hquad]
    have hx1 : 1 < x := by
      have : 1 < x ^ 2 := by linarith
      nlinarith
    have hsqrt : 2 * x - 1 = √5 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * x - 1), hsq5]
    rw [Real.goldenRatio]
    linarith
  · rintro rfl
    rw [reciprocalUpdate_def]
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    rw [eq_comm, ← sub_eq_zero]
    have hdiff : Real.goldenRatio - (1 + 1 / Real.goldenRatio) =
        (Real.goldenRatio ^ 2 - (Real.goldenRatio + 1)) / Real.goldenRatio := by
      field_simp
    rw [hdiff, hsq, sub_self, zero_div]

/-- Iterating `reciprocalUpdate` from `1` produces successive Fibonacci ratios `F_{n+2} / F_{n+1}`.
-/
theorem reciprocalUpdate_iterate_fib (n : ℕ) :
    (reciprocalUpdate^[n]) 1 = (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) := by
  induction n with
  | zero => simp [Nat.fib_one, Nat.fib_two]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, reciprocalUpdate_def]
    have hpos1 : (0 : ℝ) < Nat.fib (n + 1) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    have hpos2 : (0 : ℝ) < Nat.fib (n + 2) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (n + 1))
    have hfib : (Nat.fib (n + 3) : ℝ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      exact_mod_cast Nat.fib_add_two
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega, hfib]
    field_simp
    ring

/-- The finite stages `(reciprocalUpdate^[n]) 1` converge to `Real.goldenRatio`. -/
theorem tendsto_reciprocalUpdate_iterate :
    Tendsto (fun n ↦ (reciprocalUpdate^[n]) 1) atTop (𝓝 Real.goldenRatio) := by
  have hfn : (fun n ↦ (reciprocalUpdate^[n]) 1) =
      fun n ↦ (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) :=
    funext reciprocalUpdate_iterate_fib
  rw [hfn]
  exact tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1)

/-! ### Continued Fraction Periodicity and Hurwitz Extremality -/

/-- `Real.goldenRatio` has a purely periodic regular continued fraction `[1; 1, 1, ...]` of
primitive period `1`. -/
theorem goldenRatio_continuedFraction_purely_periodic :
    Real.IsPurelyPeriodicWith Real.goldenRatio 1 ∧
      Real.IsPrimitivePeriod Real.goldenRatio 1 :=
  Real.goldenRatio_isPurelyPeriodicWith_one

/-- Every partial quotient of the regular continued fraction of `Real.goldenRatio` equals `1`
(`[1; 1, 1, ...]`). -/
theorem goldenRatio_cfPartQuot_eq_one (n : ℕ) :
    Dynamics.cfPartQuot Real.goldenRatio n = 1 := by
  have hper := goldenRatio_continuedFraction_purely_periodic.1.add_mul n 0
  simp only [zero_add, mul_one] at hper
  rw [hper, Dynamics.cfPartQuot_zero, Int.floor_eq_iff]
  have hsq : (√5) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ √5 := Real.sqrt_nonneg 5
  rw [Real.goldenRatio, Int.cast_one]
  constructor <;> nlinarith

/-- Hurwitz's theorem: every irrational real number `ξ` admits infinitely many rational
approximations `q` with `|ξ - q| < 1 / (√5 * q.den ^ 2)`. -/
theorem hurwitz_irrational_approx {ξ : ℝ} (hξ : Irrational ξ) :
    {q : ℚ | |ξ - q| < 1 / (√5 * (q.den : ℝ) ^ 2)}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hξ

/-- The Markov--Lagrange approximation constant of `Real.goldenRatio` is `1 / √5`. -/
theorem goldenRatio_markovConstant :
    TauCeti.markovConstant Real.goldenRatio = 1 / √5 :=
  TauCeti.markovConstant_goldenRatio

/-- `Real.goldenRatio` attains the maximal Markov--Lagrange approximation constant `1 / √5`
among all real numbers. -/
theorem markovConstant_le_goldenRatio (ξ : ℝ) :
    TauCeti.markovConstant ξ ≤ TauCeti.markovConstant Real.goldenRatio := by
  rw [goldenRatio_markovConstant]
  exact TauCeti.markovConstant_le_one_div_sqrt_five ξ

/-- Hurwitz extremality of `Real.goldenRatio`: for any constant `C > √5`, only finitely many
rationals `r` satisfy `|φ - r| < 1 / (C * r.den ^ 2)`. -/
theorem goldenRatio_hurwitz_extremal {C : ℝ} (hC : √5 < C) :
    {r : ℚ | |Real.goldenRatio - r| < 1 / (C * (r.den : ℝ) ^ 2)}.Finite :=
  Real.finite_rat_abs_sub_goldenRatio_lt_of_sqrt_five_lt hC

/-! ### Geometric Fibonacci Alignment Identities -/

/-- The Fibonacci partition identity `F_n + F_{n+1} = F_{n+2}`. -/
theorem fibonacci_alignment_add (n : ℕ) : Nat.fib n + Nat.fib (n + 1) = Nat.fib (n + 2) :=
  (Nat.fib_add_two).symm

/-- The difference check `F_{n+4} - F_{n+2} = F_{n+3}`. -/
theorem fibonacci_alignment_sub (n : ℕ) : Nat.fib (n + 4) - Nat.fib (n + 2) = Nat.fib (n + 3) := by
  have h : Nat.fib (n + 2) + Nat.fib (n + 3) = Nat.fib (n + 4) := (Nat.fib_add_two).symm
  omega

/-- Concrete consecutive Fibonacci triples `{5, 8, 13, 21, 34}` and `{144, 233, 377}`
exhibiting the alignment pattern. -/
theorem fibonacci_alignment_concrete_witnesses :
    (Nat.fib 5 + Nat.fib 6 = Nat.fib 7 ∧ Nat.fib 7 = 13 ∧ Nat.fib 9 - Nat.fib 7 = Nat.fib 8) ∧
      (Nat.fib 12 + Nat.fib 13 = Nat.fib 14 ∧ Nat.fib 12 = 144 ∧ Nat.fib 13 = 233 ∧
        Nat.fib 14 = 377) := by
  decide

end Papers.arxiv_2510_08934
