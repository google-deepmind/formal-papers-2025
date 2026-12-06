module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField

/-!
# Preliminaries on Heights, Linear Forms in Logarithms, and Continued-Fraction Reduction

This module formalizes Section 2 (*Preliminaries*, lines 222–307) of Kouèssi Norbert Adédji,
Marija Bliznac Trebješanin, and Jelena Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or
Difference of Two $g$-Repdigits* (`arXiv:2507.12906v2`, `main.tex`), together with shared
elementary logarithmic, exponential, and rational continued-fraction reduction bounds used across
the sum and difference analyses.

Rational logarithmic height formulas, the Guzmán–Luca logarithmic inequality (Lemma 6), elementary
logarithmic and exponential bounds, and the Baker–Davenport / Dujella–Pethő continued-fraction
reduction lemmas (Lemma 7) are proved under standard Lean axioms. The Bugeaud–Mignotte–Siksek /
Matveev lower bound for real multiplicative linear forms (Lemma 5) and its specialization to three
positive rational bases are deduced from `PaperLib.Real.matveev_linearForm_log` (via
`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`) and
`PaperLib.Real.satisfiesMatveevBound_of_ne_zero`.

## Main declarations

- `Papers.arxiv_2507_12906.absLogHeight₁_rat_eq_log_max`,
  `Papers.arxiv_2507_12906.absLogHeight₁_div_int_of_coprime`,
  `Papers.arxiv_2507_12906.absLogHeight₁_div_nat_le`: absolute logarithmic height formulas and
  upper bounds for nonzero rational numbers and integer/natural quotients.
- `Papers.arxiv_2507_12906.bms_abs_mulLinearFormSubOne_ge_exp`,
  `Papers.arxiv_2507_12906.log_abs_rat_three_gt`: Matveev / Bugeaud–Mignotte–Siksek lower bound
  for real algebraic multiplicative forms and specialization to three positive rational bases over
  $\mathbb{Q}$.
- `Papers.arxiv_2507_12906.matveev_three_const_lt`,
  `Papers.arxiv_2507_12906.matveev_three_const_lt_c2`,
  `Papers.arxiv_2507_12906.matveev_three_const_mul_two_six_lt_c1`: explicit numerical upper bounds
  on $1.4 \cdot 30^6 \cdot 3^{4.5}$.
- `Papers.arxiv_2507_12906.lt_two_pow_mul_log_pow_of_div_log_pow_lt`: Guzmán–Luca transformation
  from $L / (\log L)^l < H$ and $(4 l^2)^l < H$ to $L < 2^l H (\log H)^l$.
- `Papers.arxiv_2507_12906.log_two_gt`, `Papers.arxiv_2507_12906.inv_log_two_lt`,
  `Papers.arxiv_2507_12906.log_three_gt`, `Papers.arxiv_2507_12906.inv_log_three_lt`,
  `Papers.arxiv_2507_12906.log_add_one_lt_one_point_six_mul_log`,
  `Papers.arxiv_2507_12906.thabit_upper_lt_rpow`,
  `Papers.arxiv_2507_12906.abs_lt_two_mul_of_abs_exp_sub_one_lt`,
  `Papers.arxiv_2507_12906.abs_lt_112_div_ten_pow_of_abs_exp_sub_one_lt`: elementary numerical,
  power, logarithm, and exponential-minus-one inequalities.
- `Papers.arxiv_2507_12906.baker_davenport_part_a`,
  `Papers.arxiv_2507_12906.baker_davenport_part_b`,
  `Papers.arxiv_2507_12906.linear_form_int_eq_zero_of_approx`: Baker–Davenport / Dujella–Pethő
  continued-fraction reduction lemmas (positive-$\varepsilon$ elimination, $\varepsilon < 0$
  congruence pin-down, and rational certificate reduction).

## Source correspondence

- `main.tex` (Section 2, lines 225–240):
  `Papers.arxiv_2507_12906.absLogHeight₁_rat_eq_log_max`,
  `Papers.arxiv_2507_12906.absLogHeight₁_div_int_of_coprime`,
  `Papers.arxiv_2507_12906.absLogHeight₁_div_nat_le`.
- `main.tex` (Lemma 5, `\label{tm:BMS}`, `\label{ineq:BMS}`, lines 245–254):
  `Papers.arxiv_2507_12906.bms_abs_mulLinearFormSubOne_ge_exp`,
  `Papers.arxiv_2507_12906.log_abs_rat_three_gt`,
  `Papers.arxiv_2507_12906.matveev_three_const_lt`,
  `Papers.arxiv_2507_12906.matveev_three_const_lt_c2`,
  `Papers.arxiv_2507_12906.matveev_three_const_mul_two_six_lt_c1`.
- `main.tex` (Lemma 6, `\label{lemma:supporting}`, lines 256–259):
  `Papers.arxiv_2507_12906.lt_two_pow_mul_log_pow_of_div_log_pow_lt`.
- `main.tex` (Lemma 7, `\label{lemma:reduction}`, `\label{eqn:baker_d}`, lines 267–307):
  `Papers.arxiv_2507_12906.baker_davenport_part_a`,
  `Papers.arxiv_2507_12906.baker_davenport_part_b`,
  `Papers.arxiv_2507_12906.linear_form_int_eq_zero_of_approx`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Rational Logarithmic Height API -/

/-- For every nonzero rational number $q \ne 0$, its absolute logarithmic height in $\mathbb{R}$
equals $\log \max(|p|, d)$ where $q = p / d$ in lowest terms with $d > 0$. -/
theorem absLogHeight₁_rat_eq_log_max {q : ℚ} (hq : q ≠ 0) :
    NumberField.absLogHeight₁ (q : ℝ) = Real.log (max (q.num.natAbs : ℝ) q.den) := by
  have hpos : (0 : ℝ) < max (q.num.natAbs : ℝ) q.den :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)))
      (le_max_left _ _)
  have hmul : Height.mulHeight₁ q = max (q.num.natAbs : ℝ) q.den := by
    rw [Rat.mulHeight₁_eq_max, Nat.cast_max]
  rw [NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
  exact le_antisymm (Real.log_le_log (Height.mulHeight₁_pos q) hmul.le)
    (Real.log_le_log hpos hmul.ge)

/-- For a nonzero integer $p \ne 0$ and a positive natural number $q > 0$ with $\gcd(p, q) = 1$,
the absolute logarithmic height of $p / q \in \mathbb{R}$ equals $\log \max(|p|, q)$. -/
theorem absLogHeight₁_div_int_of_coprime {p : ℤ} {q : ℕ} (hp : p ≠ 0) (hq : 0 < q)
    (hcop : Int.gcd p q = 1) :
    NumberField.absLogHeight₁ ((p : ℝ) / q) = Real.log (max (p.natAbs : ℝ) q) := by
  have hrat_ne : ((p : ℚ) / q) ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hq.ne')
  have hcast : ((p : ℝ) / q) = (((p : ℚ) / q : ℚ) : ℝ) := by push_cast; rfl
  have hqZ : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  have hnum : ((p : ℚ) / ((q : ℤ) : ℚ)).num = p := Rat.num_div_eq_of_coprime hqZ hcop
  have hden : ((p : ℚ) / ((q : ℤ) : ℚ)).den = q :=
    Int.ofNat.inj (Rat.den_div_eq_of_coprime hqZ hcop)
  rw [hcast, absLogHeight₁_rat_eq_log_max hrat_ne,
    show ((p : ℚ) / (q : ℚ)) = (p : ℚ) / ((q : ℤ) : ℚ) by simp, hnum, hden]

/-- For positive natural numbers $a, b \ge 1$, the absolute logarithmic height of $a / b$ in
$\mathbb{R}$ is at most $\log \max(a, b)$. -/
theorem absLogHeight₁_div_nat_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    NumberField.absLogHeight₁ ((a : ℝ) / b) ≤ Real.log (max (a : ℝ) b) := by
  set g : ℕ := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha' : 0 < a / g := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hb' : 0 < b / g := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hcop : Int.gcd ((a / g : ℕ) : ℤ) ((b / g : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.coprime_div_gcd_div_gcd hg).gcd_eq_one
  have hdiv_eq : ((a : ℝ) / b) = (((a / g : ℕ) : ℤ) : ℝ) / (b / g : ℕ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have ha_eq : (a : ℝ) = ((a / g : ℕ) : ℝ) * g := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
    have hb_eq : (b : ℝ) = ((b / g : ℕ) : ℝ) * g := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
    rw [Int.cast_natCast, ha_eq, hb_eq, mul_div_mul_right _ _ hgR]
  rw [hdiv_eq, absLogHeight₁_div_int_of_coprime (Int.natCast_ne_zero.mpr ha'.ne') hb' hcop,
    Int.natAbs_natCast]
  refine Real.log_le_log (lt_of_lt_of_le (Nat.cast_pos.mpr ha') (le_max_left _ _)) ?_
  exact max_le_max (Nat.cast_le.mpr (Nat.div_le_self a g)) (Nat.cast_le.mpr (Nat.div_le_self b g))

/-! ### Matveev / Bugeaud–Mignotte–Siksek Lower Bound and Three-Logarithm Specialization -/

/-- Exponential lower bound for a nonzero multiplicative linear form minus one
$\Lambda = \prod_{j=1}^s \gamma_j^{b_j} - 1 \ne 0$ over a finite-dimensional real number field
$E \subseteq \mathbb{R}$ with positive algebraic bases $\gamma_j > 0$ and nonzero integer
exponents $b_j \ne 0$. -/
theorem bms_abs_mulLinearFormSubOne_ge_exp {s : ℕ} (hs : 1 ≤ s)
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin s → E) (b : Fin s → ℤ) (B : ℝ) (A : Fin s → ℝ)
    (hγ_pos : ∀ j : Fin s, 0 < (γ j : ℝ))
    (hb_ne : ∀ j : Fin s, b j ≠ 0)
    (hΛ : PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (γ j : ℝ)) ≠ 0)
    (hB : ∀ j : Fin s, |(b j : ℝ)| ≤ B)
    (hA : ∀ j : Fin s,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j) :
    Real.exp (-PaperLib.Real.matveevLowerBoundRHS s (Module.finrank ℚ E) B A) ≤
      |PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (γ j : ℝ))| := by
  have hlt := PaperLib.Real.matveev_linearForm_log hs E γ b B A hγ_pos hb_ne hΛ hB hA
  rw [← Real.exp_log (abs_pos.mpr hΛ)]
  exact (Real.exp_lt_exp.mpr hlt).le

/-- Specialization of Matveev's lower bound over $\mathbb{Q}$ ($D = 1$) to three positive rational
bases $q_1, q_2, q_3 > 0$ and arbitrary integer exponents $b_1, b_2, b_3 \in \mathbb{Z}$ with
$q_1^{b_1} q_2^{b_2} q_3^{b_3} - 1 \ne 0$. -/
theorem log_abs_rat_three_gt {q₁ q₂ q₃ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃)
    {b₁ b₂ b₃ : ℤ} {B A₁ A₂ A₃ : ℝ}
    (hΛ : (q₁ : ℝ) ^ b₁ * (q₂ : ℝ) ^ b₂ * (q₃ : ℝ) ^ b₃ - 1 ≠ 0)
    (hB₁ : |(b₁ : ℝ)| ≤ B) (hB₂ : |(b₂ : ℝ)| ≤ B) (hB₃ : |(b₃ : ℝ)| ≤ B)
    (hA₁ : max (NumberField.absLogHeight₁ (q₁ : ℝ)) (max |Real.log (q₁ : ℝ)| 0.16) ≤ A₁)
    (hA₂ : max (NumberField.absLogHeight₁ (q₂ : ℝ)) (max |Real.log (q₂ : ℝ)| 0.16) ≤ A₂)
    (hA₃ : max (NumberField.absLogHeight₁ (q₃ : ℝ)) (max |Real.log (q₃ : ℝ)| 0.16) ≤ A₃) :
    -(1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * (A₁ * A₂ * A₃)) <
      Real.log |(q₁ : ℝ) ^ b₁ * (q₂ : ℝ) ^ b₂ * (q₃ : ℝ) ^ b₃ - 1| := by
  let E : IntermediateField ℚ ℝ := ⊥
  let γ : Fin 3 → E := ![algebraMap ℚ E q₁, algebraMap ℚ E q₂, algebraMap ℚ E q₃]
  let b : Fin 3 → ℤ := ![b₁, b₂, b₃]
  let A : Fin 3 → ℝ := ![A₁, A₂, A₃]
  have hγ_coe : (fun i : Fin 3 ↦ (γ i : ℝ)) = ![(q₁ : ℝ), (q₂ : ℝ), (q₃ : ℝ)] := by
    ext i; fin_cases i <;> simp [γ]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; rw [congrFun hγ_coe i]; fin_cases i
    · exact Rat.cast_pos.mpr hq₁
    · exact Rat.cast_pos.mpr hq₂
    · exact Rat.cast_pos.mpr hq₃
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i : Fin 3 ↦ (γ i : ℝ)) =
      (q₁ : ℝ) ^ b₁ * (q₂ : ℝ) ^ b₂ * (q₃ : ℝ) ^ b₃ - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three,
      congrFun hγ_coe 0, congrFun hγ_coe 1, congrFun hγ_coe 2]; rfl
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := by
    intro i; fin_cases i
    · exact hB₁
    · exact hB₂
    · exact hB₃
  have hdeg : Module.finrank ℚ E = 1 := IntermediateField.finrank_bot
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    intro i; rw [hdeg, Nat.cast_one, one_mul, congrFun hγ_coe i]; fin_cases i
    · exact hA₁
    · exact hA₂
    · exact hA₃
  have hmat := PaperLib.Real.satisfiesMatveevBound_of_ne_zero E hγ_pos (hΛ_eq.symm ▸ hΛ) hB hA
  rw [PaperLib.Real.satisfiesMatveevBound_iff, hΛ_eq, PaperLib.Real.matveevLowerBoundRHS_def,
    hdeg, Nat.cast_one, Real.log_one, Fin.prod_univ_three] at hmat
  have hprod : A 0 * A 1 * A 2 = A₁ * A₂ * A₃ := rfl
  rw [hprod] at hmat; linarith

/-- Explicit numerical bound $1.4 \cdot 30^6 \cdot 3^{4.5} < 1.432 \cdot 10^{11}$. -/
theorem matveev_three_const_lt : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) < 1.432 * 10 ^ 11 := by
  have hrpow_sq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = (3 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      show (4.5 : ℝ) * (2 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  have hsq : (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ)) ^ 2 < (1.432 * (10 : ℝ) ^ 11) ^ 2 := by
    rw [mul_pow, hrpow_sq]; norm_num
  have hnn : 0 ≤ 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) := by positivity
  nlinarith

/-- Numerical constant bound $1.4 \cdot 30^6 \cdot 3^{4.5} < 1.44 \cdot 10^{11}$. -/
theorem matveev_three_const_lt_c2 : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) < 1.44 * 10 ^ 11 := by
  linarith [matveev_three_const_lt]

/-- Numerical constant bound $1.4 \cdot 30^6 \cdot 3^{4.5} \cdot 2.6 < 3.73 \cdot 10^{11}$. -/
theorem matveev_three_const_mul_two_six_lt_c1 :
    1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6 < 3.73 * 10 ^ 11 := by
  linarith [matveev_three_const_lt]

/-! ### Guzmán–Luca Supporting Inequality -/

/-- If $l \ge 1$, $(4 l^2)^l < H$, and $L / (\log L)^l < H$, then $L < 2^l H (\log H)^l$. -/
theorem lt_two_pow_mul_log_pow_of_div_log_pow_lt {l : ℕ} {H L : ℝ} (hl : 1 ≤ l)
    (hH : (4 * (l : ℝ) ^ 2) ^ l < H) (hL : L / (Real.log L) ^ l < H) :
    L < 2 ^ l * H * (Real.log H) ^ l := by
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl_pos : (0 : ℝ) < l := by linarith
  have h4l2_ge : (4 : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by nlinarith
  have hpow_ge : (4 : ℝ) ≤ (4 * (l : ℝ) ^ 2) ^ l :=
    (by simpa using h4l2_ge : (4 : ℝ) ≤ (4 * (l : ℝ) ^ 2) ^ 1).trans
      (pow_le_pow_right₀ (by linarith) hl)
  have hH_pos : 0 < H := by linarith
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogH_gt : 2 * (l : ℝ) * Real.log (2 * (l : ℝ)) < Real.log H := by
    have hlog := Real.log_lt_log (by positivity) hH
    rw [Real.log_pow, show 4 * (l : ℝ) ^ 2 = (2 * (l : ℝ)) ^ 2 by ring, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hlogH_gt_l : (l : ℝ) < Real.log H := by
    have hlog2l : 1 / 2 < Real.log (2 * (l : ℝ)) := by
      have h1 : Real.log 2 ≤ Real.log (2 * (l : ℝ)) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [lt_iff_not_ge, Real.log_le_iff_le_exp (by norm_num), not_le]
        have hexp : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    nlinarith
  have hlogH_pos : 0 < Real.log H := by linarith
  set x₀ : ℝ := 2 ^ l * H * (Real.log H) ^ l
  have hx₀_pos : 0 < x₀ := by positivity
  have hlog_x₀_lt : Real.log x₀ < 2 * Real.log H := by
    have hlog_yl : Real.log (Real.log H / (l : ℝ)) < Real.log H / (2 * (l : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogH_pos (by positivity : (0 : ℝ) < 2 * l))
      rw [Real.log_div hlogH_pos.ne' (by positivity),
        Real.log_mul (by norm_num) hl_pos.ne'] at h1
      rw [Real.log_div hlogH_pos.ne' hl_pos.ne']
      linarith
    have hlog2y : Real.log (2 * Real.log H) < Real.log H / (l : ℝ) := by
      have hsplit : 2 * Real.log H = (2 * (l : ℝ)) * (Real.log H / (l : ℝ)) := by
        field_simp [hl_pos.ne']
      rw [hsplit, Real.log_mul (by positivity) (div_pos hlogH_pos hl_pos).ne']
      have h1 : Real.log (2 * (l : ℝ)) < Real.log H / (2 * (l : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hadd : Real.log H / (2 * (l : ℝ)) + Real.log H / (2 * (l : ℝ)) =
          Real.log H / (l : ℝ) := by ring
      linarith
    have hx₀_log : Real.log x₀ = Real.log H + (l : ℝ) * Real.log (2 * Real.log H) := by
      dsimp only [x₀]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hH_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hlogH_pos.ne']
      ring
    rw [hx₀_log]
    have := mul_lt_mul_of_pos_left hlog2y hl_pos
    rw [mul_div_cancel₀ _ hl_pos.ne'] at this
    linarith
  have hlog_x₀_gt : (l : ℝ) < Real.log x₀ := by
    have hH_le_x₀ : H ≤ x₀ := by
      dsimp only [x₀]
      have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      have hlg : (1 : ℝ) ≤ (Real.log H) ^ l := one_le_pow₀ (by linarith)
      have hprod : (1 : ℝ) ≤ 2 ^ l * (Real.log H) ^ l := by nlinarith
      nlinarith
    exact lt_of_lt_of_le hlogH_gt_l (Real.log_le_log hH_pos hH_le_x₀)
  by_contra hnot
  push Not at hnot
  have hmono : MonotoneOn (fun x : ℝ ↦ x / (Real.log x) ^ l) (Set.Ici (Real.exp l)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp l))
    · refine continuousOn_id.div (ContinuousOn.pow (ContinuousOn.log continuousOn_id ?_) l) ?_
      · intro x hx; exact (lt_of_lt_of_le (Real.exp_pos _) hx).ne'
      · intro x hx
        have hxl : (l : ℝ) ≤ Real.log x := by
          rw [← Real.log_exp (l : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hx
        exact (pow_pos (by linarith) l).ne'
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
      have hlogx_gt : (l : ℝ) < Real.log x := by
        rw [← Real.log_exp (l : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) hx
      have hd : HasDerivAt (fun y : ℝ ↦ y / (Real.log y) ^ l)
          ((1 * (Real.log x) ^ l - x * ((l : ℝ) * (Real.log x) ^ (l - 1) * x⁻¹)) /
            ((Real.log x) ^ l) ^ 2) x :=
        (hasDerivAt_id x).div (((Real.hasDerivAt_log hx_pos.ne').pow l))
          (pow_pos (by linarith) l).ne'
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
      have hlogx_gt : (l : ℝ) < Real.log x := by
        rw [← Real.log_exp (l : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) hx
      have hd : HasDerivAt (fun y : ℝ ↦ y / (Real.log y) ^ l)
          ((1 * (Real.log x) ^ l - x * ((l : ℝ) * (Real.log x) ^ (l - 1) * x⁻¹)) /
            ((Real.log x) ^ l) ^ 2) x :=
        (hasDerivAt_id x).div (((Real.hasDerivAt_log hx_pos.ne').pow l))
          (pow_pos (by linarith) l).ne'
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hsplit : (Real.log x) ^ l = Real.log x * (Real.log x) ^ (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
      have hx_cancel : x * ((l : ℝ) * (Real.log x) ^ (l - 1) * x⁻¹) =
          (l : ℝ) * (Real.log x) ^ (l - 1) := by field_simp [hx_pos.ne']
      rw [one_mul, hsplit, hx_cancel]
      have : 0 ≤ (Real.log x - (l : ℝ)) * (Real.log x) ^ (l - 1) :=
        mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
      linarith
  have hx₀_mem : x₀ ∈ Set.Ici (Real.exp l) := by
    rw [Set.mem_Ici, ← Real.exp_log hx₀_pos]
    exact Real.exp_le_exp.mpr hlog_x₀_gt.le
  have hL_mem : L ∈ Set.Ici (Real.exp l) :=
    Set.mem_Ici.mpr (le_trans hx₀_mem hnot)
  have hfx₀_le : x₀ / (Real.log x₀) ^ l ≤ L / (Real.log L) ^ l := hmono hx₀_mem hL_mem hnot
  have hpow_lt : (Real.log x₀) ^ l < (2 * Real.log H) ^ l :=
    pow_lt_pow_left₀ hlog_x₀_lt (by linarith) (by omega)
  have hH_lt_fx₀ : H < x₀ / (Real.log x₀) ^ l := by
    rw [lt_div_iff₀ (pow_pos (by linarith) l)]
    dsimp only [x₀]
    rw [mul_pow] at hpow_lt
    have := mul_lt_mul_of_pos_left hpow_lt hH_pos
    linarith
  linarith

/-! ### Shared Elementary Logarithm and Exponential Bounds -/

private lemma two_mul_sum_le_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
      Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x ↦ 2 * (∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
  let f' : ℝ → ℝ := fun x ↦ 2 * (∑ k ∈ Finset.range N, x ^ (2 * k))
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x)
  let g' : ℝ → ℝ := fun x ↦ (1 + x)⁻¹ + (1 - x)⁻¹
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) ↦
      ((hasDerivAt_pow (2 * k + 1) x).div_const (2 * (k : ℝ) + 1))
    refine (h.congr_deriv (Finset.sum_congr rfl fun k _ ↦ ?_)).const_mul 2
    have hk_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [Nat.add_sub_cancel, hcast, mul_div_cancel_left₀ _ hk_ne]
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun _ hx ↦ by linarith [hx.1]
    · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun _ hx ↦ by linarith [hx.2]
  have hg_deriv : ∀ x ∈ Set.Ico 0 t, HasDerivWithinAt g (g' x) (Set.Ici x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + x)⁻¹ x := by
      simpa using (HasDerivAt.const_add 1 (hasDerivAt_id' x)).log (by linarith [hx.1])
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - x)⁻¹) x :=
      ((HasDerivAt.fun_sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x)).log
        (by linarith [hx.2])).congr_deriv (by ring)
    exact (HasDerivAt.fun_sub h1 h2).congr_deriv (by simp [g', sub_neg_eq_add]) |>.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico 0 t, f' x ≤ g' x := by
    intro x hx
    have h1mx2 : 0 < 1 - x ^ 2 := sub_pos.mpr (by nlinarith [hx.1, hx.2])
    have hgeom : (1 - x ^ 2) * (∑ k ∈ Finset.range N, x ^ (2 * k)) = 1 - (x ^ 2) ^ N := by
      rw [Finset.sum_congr rfl fun k _ ↦ pow_mul x 2 k, mul_comm, geom_sum_mul_neg]
    have hg'_eq : g' x = 2 / (1 - x ^ 2) := by
      have hp1 : 1 + x ≠ 0 := by linarith [hx.1]
      have hm1 : 1 - x ≠ 0 := by linarith [hx.2]
      change (1 + x)⁻¹ + (1 - x)⁻¹ = 2 / (1 - x ^ 2); field_simp [hp1, hm1]; ring
    rw [hg'_eq, le_div_iff₀ h1mx2]
    have hprod : f' x * (1 - x ^ 2) = 2 * (1 - (x ^ 2) ^ N) := by
      calc f' x * (1 - x ^ 2)
          = 2 * ((1 - x ^ 2) * ∑ k ∈ Finset.range N, x ^ (2 * k)) := by simp [f']; ring
        _ = 2 * (1 - (x ^ 2) ^ N) := by rw [hgeom]
    have hpow_nn : 0 ≤ (x ^ 2) ^ N := by positivity
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf_deriv x).hasDerivWithinAt)
    (by simp [f, g]) hg_cont hg_deriv hbound (Set.right_mem_Icc.mpr ht0)
  simpa [f, g, Real.log_div (by linarith : 1 + t ≠ 0) (by linarith : 1 - t ≠ 0)] using hle

/-- Numerical lower bound $0.6931 < \log 2$. -/
theorem log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  have h := two_mul_sum_le_log_one_add_div_one_sub (t := 1 / 3) (by norm_num) (by norm_num) 4
  have hval : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [hval] at h; norm_num [Finset.sum_range_succ] at h; linarith

/-- Numerical upper bound $1 / \log 2 < 1.5$. -/
theorem inv_log_two_lt : 1 / Real.log 2 < 1.5 := by
  rw [div_lt_iff₀ (lt_trans (by norm_num) log_two_gt)]; linarith [log_two_gt]

/-- Numerical lower bound $1.0986 < \log 3$. -/
theorem log_three_gt : (1.0986 : ℝ) < Real.log 3 := by
  have h := two_mul_sum_le_log_one_add_div_one_sub (t := 1 / 2) (by norm_num) (by norm_num) 7
  have hval : ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 := by norm_num
  rw [hval] at h; norm_num [Finset.sum_range_succ] at h; linarith

/-- Numerical upper bound $1 / \log 3 < 0.92$. -/
theorem inv_log_three_lt : 1 / Real.log 3 < 0.92 := by
  rw [div_lt_iff₀ (lt_trans (by norm_num) log_three_gt)]; linarith [log_three_gt]

/-- For every integer $b \ge 2$, $\log(b + 1) < 1.6 \log b$. -/
theorem log_add_one_lt_one_point_six_mul_log {b : ℕ} (hb : 2 ≤ b) :
    Real.log ((b : ℝ) + 1) < 1.6 * Real.log b := by
  set u : ℝ := (b : ℝ) - 2
  have hu : 0 ≤ u := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hb)
  have hpow : ((b : ℝ) + 1) ^ 5 < (b : ℝ) ^ 8 := by
    have hid : (b : ℝ) ^ 8 - ((b : ℝ) + 1) ^ 5 = u ^ 8 + 16 * u ^ 7 + 112 * u ^ 6 +
        447 * u ^ 5 + 1105 * u ^ 4 + 1702 * u ^ 3 + 1522 * u ^ 2 + 619 * u + 13 := by
      simp only [u]; ring
    have hpos : 0 < u ^ 8 + 16 * u ^ 7 + 112 * u ^ 6 + 447 * u ^ 5 + 1105 * u ^ 4 +
        1702 * u ^ 3 + 1522 * u ^ 2 + 619 * u + 13 := by positivity
    linarith
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- For every integer $b \ge 2$ and every $n \in \mathbb{N}$,
$(b + 1) b^n + 1 < ((b + 1) b^n)^{1.3}$. -/
theorem thabit_upper_lt_rpow {b n : ℕ} (hb : 2 ≤ b) :
    ((b : ℝ) + 1) * (b : ℝ) ^ n + 1 < (((b : ℝ) + 1) * (b : ℝ) ^ n) ^ (1.3 : ℝ) := by
  have hbR : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hb
  have hbn : (1 : ℝ) ≤ (b : ℝ) ^ n := one_le_pow₀ (by linarith)
  set X : ℝ := ((b : ℝ) + 1) * (b : ℝ) ^ n
  have hX3 : 3 ≤ X := by nlinarith
  have hpow10 : (X + 1) ^ 10 < X ^ 13 := by
    have hp1 : (X + 1) ^ 10 ≤ ((4 / 3 : ℝ) * X) ^ 10 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 10
    have hp2 : ((4 / 3 : ℝ) * X) ^ 10 < 27 * X ^ 10 := by
      rw [mul_pow]; exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by linarith) 10)
    have hp3 : 27 * X ^ 10 ≤ X ^ 13 := by
      have h3 : (27 : ℝ) ≤ X ^ 3 := by
        calc (27 : ℝ) = 3 ^ 3 := by norm_num
          _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX3 3
      calc 27 * X ^ 10 ≤ X ^ 3 * X ^ 10 :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) 10)
        _ = X ^ 13 := by ring
    linarith
  have hrpow := Real.rpow_lt_rpow (by positivity) hpow10 (by norm_num : (0 : ℝ) < 1 / 10)
  rw [← Real.rpow_natCast (X + 1) 10, ← Real.rpow_natCast X 13,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by linarith)] at hrpow
  norm_num at hrpow; rw [show (1.3 : ℝ) = 13 / 10 by norm_num]; exact hrpow

/-- If $\delta \le 1/2$ and $|\mathrm{e}^\Gamma - 1| < \delta$, then $|\Gamma| < 2 \delta$. -/
theorem abs_lt_two_mul_of_abs_exp_sub_one_lt {Γ δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : |Real.exp Γ - 1| < δ) : |Γ| < 2 * δ := by
  rcases le_or_gt 0 Γ with hΓ | hΓ
  · have hexp_ge := Real.add_one_le_exp Γ
    have habs_exp : Real.exp Γ - 1 < δ := (le_abs_self _).trans_lt h
    rw [abs_of_nonneg hΓ]; linarith
  · have h1m : 1 - Real.exp Γ < δ := by linarith [neg_lt_of_abs_lt h]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Γ)) (Real.exp_nonneg Γ)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [abs_of_neg hΓ]; nlinarith

/-- If $w \ge 3$ and $|\mathrm{e}^\Gamma - 1| < 10^{-(w - 2)}$, then
$|\Gamma| < 112 / 10^w$. -/
theorem abs_lt_112_div_ten_pow_of_abs_exp_sub_one_lt {Γ : ℝ} {w : ℕ} (hw : 3 ≤ w)
    (h : |Real.exp Γ - 1| < 1 / (10 : ℝ) ^ (w - 2)) :
    |Γ| < 112 / (10 : ℝ) ^ w := by
  have hw2 : 2 ≤ w := le_trans (by decide : 2 ≤ 3) hw
  have hpow_split : (10 : ℝ) ^ w = (10 : ℝ) ^ (w - 2) * 100 := by
    conv_lhs => rw [← Nat.sub_add_cancel hw2, pow_add]
    norm_num
  have hδ_eq : 1 / (10 : ℝ) ^ (w - 2) = 100 / (10 : ℝ) ^ w := by rw [hpow_split]; field_simp
  have hδ_le : 1 / (10 : ℝ) ^ (w - 2) ≤ 1 / 10 := by
    have h10_le := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.sub_le_sub_right hw 2)
    rw [pow_one] at h10_le; exact one_div_le_one_div_of_le (by norm_num) h10_le
  have h10w_pos : 0 < (10 : ℝ) ^ w := by positivity
  rcases le_or_gt 0 Γ with hΓ | hΓ
  · have hexp_ge := Real.add_one_le_exp Γ
    have habs_exp : Real.exp Γ - 1 < 100 / (10 : ℝ) ^ w := hδ_eq ▸ (le_abs_self _).trans_lt h
    have h100_lt := div_lt_div_of_pos_right (by norm_num : (100 : ℝ) < 112) h10w_pos
    rw [abs_of_nonneg hΓ]; linarith
  · have h1m_δ : 1 - Real.exp Γ < 1 / (10 : ℝ) ^ (w - 2) := by linarith [neg_lt_of_abs_lt h]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Γ)) (Real.exp_nonneg Γ)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have h1m_100 : 1 - Real.exp Γ < 100 / (10 : ℝ) ^ w := hδ_eq ▸ h1m_δ
    have h9 : (-Γ) * (9 / 10) < 100 / (10 : ℝ) ^ w := by nlinarith
    have h1000 : (10 / 9 : ℝ) * (100 / (10 : ℝ) ^ w) < 112 / (10 : ℝ) ^ w := by
      rw [show (10 / 9 : ℝ) * (100 / (10 : ℝ) ^ w) = (1000 / 9) / (10 : ℝ) ^ w by ring]
      exact div_lt_div_of_pos_right (by norm_num) h10w_pos
    rw [abs_of_neg hΓ]; linarith

/-! ### Baker–Davenport Continued-Fraction Reduction and Rational Certificate -/

private lemma abs_convergent_err_lt_inv_den {τ : ℝ} (hτ : Irrational τ) (k : ℕ) :
    |((τ.convergent k).den : ℝ) * τ - (τ.convergent k).num| < 1 / (τ.convergent k).den := by
  have hsum := Real.den_convergent_mul_abs_err_add_eq_one (hτ.not_of_terminatedAt k)
  set q₀ : ℕ := (τ.convergent k).den
  set q₁ : ℕ := (τ.convergent (k + 1)).den
  set p₁ : ℤ := (τ.convergent (k + 1)).num
  have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr (τ.convergent k).pos
  have hq_mono : (q₀ : ℝ) ≤ q₁ := Nat.cast_le.mpr (Real.monotone_den_convergent τ k.le_succ)
  have herr₁_ne : (q₁ : ℝ) * τ - p₁ ≠ 0 := fun h0 ↦
    hτ.ne_rat (p₁ / q₁) (by
      push_cast
      exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (τ.convergent (k + 1)).pos.ne') (by linarith))
  have herr₁_pos : 0 < |(q₁ : ℝ) * τ - p₁| := abs_pos.mpr herr₁_ne
  have hle := mul_le_mul_of_nonneg_right hq_mono (abs_nonneg ((q₀ : ℝ) * τ - (τ.convergent k).num))
  rw [lt_div_iff₀ hq₀_pos, mul_comm]; nlinarith

/-- **Baker–Davenport / Dujella–Pethő reduction, part (a)**: for any real $\tau$, convergent-style
fraction denominator $q = \tau.\mathrm{convergent}(k).\mathrm{den} > 6 M$, real parameters $A > 0$,
$B > 1$, $\mu \in \mathbb{R}$, and $\varepsilon = \|\mu q\| - M \|\tau q\| > 0$, the double
inequality $0 < |m \tau - n + \mu| < A B^{-w}$ has no solution with $m \le M$ and
$w \ge \log(A q / \varepsilon) / \log B$. -/
theorem baker_davenport_part_a {M k : ℕ} {τ A B μ : ℝ}
    (_hA : 0 < A) (hB : 1 < B)
    (hq : 6 * M < (τ.convergent k).den)
    (hε : 0 < Real.distInt (μ * (τ.convergent k).den) -
      (M : ℝ) * Real.distInt (τ * (τ.convergent k).den))
    {m : ℕ} (hm : m ≤ M) {n : ℤ} {w : ℝ}
    (hw : Real.log (A * (τ.convergent k).den /
      (Real.distInt (μ * (τ.convergent k).den) -
        (M : ℝ) * Real.distInt (τ * (τ.convergent k).den))) / Real.log B ≤ w) :
    ¬ (0 < |(m : ℝ) * τ - n + μ| ∧ |(m : ℝ) * τ - n + μ| < A * B ^ (-w)) := by
  rintro ⟨_, hlt⟩
  set q : ℕ := (τ.convergent k).den
  set ε : ℝ := Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq (τ * q)
  have hdist : Real.distInt (μ * q) ≤ (q : ℝ) * |(m : ℝ) * τ - n + μ| +
      (M : ℝ) * Real.distInt (τ * q) := by
    have hle := Real.distInt_le_abs_sub_int (μ * q) (n * (q : ℤ) - (m : ℤ) * p)
    have hid : μ * (q : ℝ) - ((n * (q : ℤ) - (m : ℤ) * p : ℤ) : ℝ) =
        (q : ℝ) * ((m : ℝ) * τ - n + μ) - (m : ℝ) * (τ * (q : ℝ) - p) := by
      push_cast; ring
    rw [hid] at hle
    have htri := hle.trans (abs_sub _ _)
    have hq_abs : |(q : ℝ) * ((m : ℝ) * τ - n + μ)| = (q : ℝ) * |(m : ℝ) * τ - n + μ| := by
      rw [abs_mul, abs_of_nonneg hq_pos.le]
    have hm_abs : |(m : ℝ) * (τ * (q : ℝ) - p)| = (m : ℝ) * |τ * (q : ℝ) - p| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [hq_abs, hm_abs, ← hp] at htri
    have hm_le : (m : ℝ) * Real.distInt (τ * q) ≤ (M : ℝ) * Real.distInt (τ * q) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Real.distInt_nonneg _)
    linarith
  have hε_lt : ε < (q : ℝ) * (A * B ^ (-w)) := by
    have := mul_lt_mul_of_pos_left hlt hq_pos
    linarith
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  have hrpow_lt : B ^ w < A * (q : ℝ) / ε := by
    rw [Real.rpow_neg hB_pos.le] at hε_lt
    have h1 : ε * B ^ w < A * (q : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hε_lt (Real.rpow_pos_of_pos hB_pos w)
      rw [show (q : ℝ) * (A * (B ^ w)⁻¹) * B ^ w = A * (q : ℝ) * ((B ^ w)⁻¹ * B ^ w) by ring,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos w).ne', mul_one] at hmul
      exact hmul
    rwa [lt_div_iff₀ hε, mul_comm]
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hB_pos w) hrpow_lt
  rw [Real.log_rpow hB_pos] at hlog_lt
  have hw_lt : w < Real.log (A * (q : ℝ) / ε) / Real.log B := (lt_div_iff₀ hlogB_pos).mpr hlog_lt
  exact not_lt_of_ge hw hw_lt

private lemma int_linear_eq_zero_of_real_bounds {q m : ℕ} {p r n : ℤ} {τ μ : ℝ}
    (hsum : (q : ℝ) * |(m : ℝ) * τ - n + μ| + (m : ℝ) * |(q : ℝ) * τ - p| +
      |(q : ℝ) * μ - r| < 1) :
    (m : ℤ) * p - (q : ℤ) * n + r = 0 := by
  have hInt_lt_one : |(((m : ℤ) * p - (q : ℤ) * n + r : ℤ) : ℝ)| < 1 := by
    have hid : (((m : ℤ) * p - (q : ℤ) * n + r : ℤ) : ℝ) =
        (q : ℝ) * ((m : ℝ) * τ - n + μ) - (m : ℝ) * ((q : ℝ) * τ - p) -
          ((q : ℝ) * μ - r) := by push_cast; ring
    rw [hid]
    have htri : |(q : ℝ) * ((m : ℝ) * τ - n + μ) - (m : ℝ) * ((q : ℝ) * τ - p) -
        ((q : ℝ) * μ - r)| ≤
        |(q : ℝ) * ((m : ℝ) * τ - n + μ)| + |(m : ℝ) * ((q : ℝ) * τ - p)| +
          |(q : ℝ) * μ - r| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have habs_q : |(q : ℝ) * ((m : ℝ) * τ - n + μ)| = (q : ℝ) * |(m : ℝ) * τ - n + μ| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    have habs_m : |(m : ℝ) * ((q : ℝ) * τ - p)| = (m : ℝ) * |(q : ℝ) * τ - p| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    linarith
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast hInt_lt_one)

/-- **Baker–Davenport / Dujella–Pethő reduction, part (b)**: for an irrational $\tau$, a convergent
$p / q = \tau.\mathrm{convergent}(k)$ with $q > 6 M$ ($M \ge 1$), real parameters $A > 0$, $B > 1$,
$\mu \in \mathbb{R}$, and $r = \lfloor \mu q + 1/2 \rfloor$, there exists a unique natural number
$m_0 < q$ satisfying $m_0 p \equiv -r \pmod{q}$, and any solution $(m, n, w)$ to
$0 < |m \tau - n + \mu| < A B^{-w}$ with $m \le M$ and $w > \log(3 A q) / \log B$ satisfies
$m = m_0$ and $m p - q n + r = 0$. -/
theorem baker_davenport_part_b {M k : ℕ} (hM : 1 ≤ M) {τ A B μ : ℝ}
    (hτ : Irrational τ) (hA : 0 < A) (hB : 1 < B)
    (hq : 6 * M < (τ.convergent k).den) :
    (∃! m₀ : ℕ, m₀ < (τ.convergent k).den ∧
      ((m₀ : ℤ) * (τ.convergent k).num ≡
        -⌊μ * ((τ.convergent k).den : ℝ) + 1 / 2⌋ [ZMOD ((τ.convergent k).den : ℤ)])) ∧
    ∀ {m : ℕ} {n : ℤ} {w : ℝ}, m ≤ M →
      Real.log (3 * A * (τ.convergent k).den) / Real.log B < w →
      0 < |(m : ℝ) * τ - n + μ| →
      |(m : ℝ) * τ - n + μ| < A * B ^ (-w) →
      ∃ m₀ : ℕ, m₀ < (τ.convergent k).den ∧
        ((m₀ : ℤ) * (τ.convergent k).num ≡
          -⌊μ * ((τ.convergent k).den : ℝ) + 1 / 2⌋ [ZMOD ((τ.convergent k).den : ℤ)]) ∧
        m = m₀ ∧
        (m : ℤ) * (τ.convergent k).num - ((τ.convergent k).den : ℤ) * n +
          ⌊μ * ((τ.convergent k).den : ℝ) + 1 / 2⌋ = 0 := by
  set p : ℤ := (τ.convergent k).num
  set q : ℕ := (τ.convergent k).den
  set r : ℤ := ⌊μ * (q : ℝ) + 1 / 2⌋
  have h6q : 6 < q := lt_of_le_of_lt (Nat.le_mul_of_pos_right 6 hM) hq
  have hq_pos : 0 < q := Nat.zero_lt_of_lt h6q
  have hqZ_pos : (0 : ℤ) < q := Nat.cast_pos.mpr hq_pos
  have hcop : IsCoprime p (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (τ.convergent k).reduced
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := hcop
    set x : ℤ := ((-r) * u) % (q : ℤ)
    have hx_nn : 0 ≤ x := Int.emod_nonneg _ hqZ_pos.ne'
    have hx_lt : x < (q : ℤ) := Int.emod_lt_of_pos _ hqZ_pos
    have hx_mod_p : x * p ≡ -r [ZMOD (q : ℤ)] := by
      have hx_mod : x ≡ (-r) * u [ZMOD (q : ℤ)] := Int.mod_modEq ((-r) * u) (q : ℤ)
      have hup_mod : u * p ≡ 1 [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩
      calc x * p ≡ ((-r) * u) * p [ZMOD (q : ℤ)] := hx_mod.mul_right p
        _ = (-r) * (u * p) := by ring
        _ ≡ (-r) * 1 [ZMOD (q : ℤ)] := hup_mod.mul_left (-r)
        _ = -r := mul_one _
    refine ⟨x.toNat, ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast (Int.toNat_of_nonneg hx_nn).symm ▸ hx_lt
    · rwa [Int.toNat_of_nonneg hx_nn]
    · rintro m₁ ⟨hm₁_lt, hm₁_mod⟩
      have hx_cast : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx_nn
      have hdvd_mul : (q : ℤ) ∣ (x - (m₁ : ℤ)) * p := by
        simpa [sub_mul] using Int.modEq_iff_dvd.mp (hm₁_mod.trans hx_mod_p.symm)
      have hdvd : (q : ℤ) ∣ x - (m₁ : ℤ) := by
        obtain ⟨d, hd⟩ := hdvd_mul
        refine ⟨u * d + (x - (m₁ : ℤ)) * v, ?_⟩
        calc x - (m₁ : ℤ)
            = (x - (m₁ : ℤ)) * 1 := (mul_one _).symm
          _ = (x - (m₁ : ℤ)) * (u * p + v * (q : ℤ)) := by rw [← huv]
          _ = u * ((x - (m₁ : ℤ)) * p) + (q : ℤ) * ((x - (m₁ : ℤ)) * v) := by ring
          _ = (q : ℤ) * (u * d + (x - (m₁ : ℤ)) * v) := by rw [hd]; ring
      have hm₁Z_lt : (m₁ : ℤ) < q := Nat.cast_lt.mpr hm₁_lt
      have habs_lt : |x - (m₁ : ℤ)| < q := abs_lt.mpr ⟨by omega, by omega⟩
      have heqZ : x - (m₁ : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs_lt
      exact Int.ofNat.inj (by linarith [heqZ, hx_cast] : (m₁ : ℤ) = ((x.toNat : ℕ) : ℤ))
  · intro m n w hmM hw hpos hlt
    have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have h6m_lt_q : 6 * m < q := lt_of_le_of_lt (Nat.mul_le_mul_left 6 hmM) hq
    have hm_lt_q : m < q := by omega
    have hfloor_le : (r : ℝ) ≤ μ * q + 1 / 2 := Int.floor_le _
    have hlt_floor : μ * (q : ℝ) + 1 / 2 < (r : ℝ) + 1 := Int.lt_floor_add_one _
    have hμ_bound : |(q : ℝ) * μ - r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm_err : (m : ℝ) * |(q : ℝ) * τ - p| < 1 / 6 := by
      have h1 : (m : ℝ) * |(q : ℝ) * τ - p| ≤ (m : ℝ) * (1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_convergent_err_lt_inv_den hτ k).le (Nat.cast_nonneg m)
      have h6mR : 6 * (m : ℝ) < q := by exact_mod_cast h6m_lt_q
      have h2 : (m : ℝ) * (1 / (q : ℝ)) < 1 / 6 := by
        rw [mul_one_div, div_lt_div_iff₀ hqR_pos (by norm_num)]; linarith
      exact lt_of_le_of_lt h1 h2
    have hlogB_pos : 0 < Real.log B := Real.log_pos hB
    have hB_pos : 0 < B := lt_trans zero_lt_one hB
    have h3Aq_pos : 0 < 3 * A * q := by positivity
    have hlog_lt : Real.log (3 * A * q) < w * Real.log B := (div_lt_iff₀ hlogB_pos).mp hw
    have hrpow_lt : B ^ (-w) < (3 * A * q)⁻¹ := by
      rw [Real.rpow_def_of_pos hB_pos, mul_comm, ← Real.exp_log (inv_pos.mpr h3Aq_pos)]
      exact Real.exp_lt_exp.mpr (by rw [Real.log_inv]; linarith)
    have hqAbw_lt : (q : ℝ) * (A * B ^ (-w)) < 1 / 3 := by
      have hABw_pos : 0 < A * B ^ (-w) := lt_trans hpos hlt
      have hmul := mul_lt_mul_of_pos_left hrpow_lt h3Aq_pos
      rw [mul_inv_cancel₀ h3Aq_pos.ne'] at hmul; linarith
    have hq_hlt : (q : ℝ) * |(m : ℝ) * τ - n + μ| < (q : ℝ) * (A * B ^ (-w)) :=
      mul_lt_mul_of_pos_left hlt hqR_pos
    have hzero : (m : ℤ) * p - (q : ℤ) * n + r = 0 :=
      int_linear_eq_zero_of_real_bounds (by linarith)
    have hmod : (m : ℤ) * p ≡ -r [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-n, by linarith⟩
    exact ⟨m, hm_lt_q, hmod, rfl, hzero⟩

/-- Rational approximation reduction certificate: if $1 \le M$, $m \le M$,
$|q \tau - p| \le 1 / (10 M)$, $|q \mu - r| \le 11 / 20$, $q \cdot \mathrm{err} \le 7 / 20$, and
$|m \tau - n + \mu| < \mathrm{err}$, then $m p - q n + r = 0$. -/
theorem linear_form_int_eq_zero_of_approx {M q m : ℕ} {p r n : ℤ} {τ μ err : ℝ}
    (hM : 1 ≤ M) (hm : m ≤ M)
    (hτ : |(q : ℝ) * τ - p| ≤ 1 / (10 * (M : ℝ)))
    (hμ : |(q : ℝ) * μ - r| ≤ 11 / 20)
    (herr : (q : ℝ) * err ≤ 7 / 20)
    (hlt : |(m : ℝ) * τ - n + μ| < err) :
    (m : ℤ) * p - (q : ℤ) * n + r = 0 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hm_le : (m : ℝ) * |(q : ℝ) * τ - p| ≤ 1 / 10 := by
    calc (m : ℝ) * |(q : ℝ) * τ - p|
        ≤ (M : ℝ) * (1 / (10 * (M : ℝ))) :=
          mul_le_mul (Nat.cast_le.mpr hm) hτ (abs_nonneg _) hM_pos.le
      _ = 1 / 10 := by field_simp [hM_pos.ne']
  have hq_lt : (q : ℝ) * |(m : ℝ) * τ - n + μ| < 7 / 20 := by
    rcases q.eq_zero_or_pos with rfl | hq
    · simp
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hq)) herr
  exact int_linear_eq_zero_of_real_bounds (by linarith)

end Papers.arxiv_2507_12906
