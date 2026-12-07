module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungki Kim, Phong Q. Nguyen, "On
   counterexamples to the Mertens conjecture", arXiv:2502.21021v1,
   https://arxiv.org/abs/2502.21021, DOI: https://doi.org/10.1007/s40993-024-00603-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof

/-!
# Main Results on Counterexamples to the Mertens Conjecture

Upper-bound deductions on the smallest counterexample $\mathfrak{x}$ to Mertens's conjecture,
Kotnik–van de Lune root calibration, shift-persistence refinements, iterated-logarithm growth-order
implications, asymptotic oscillation records, and zeta-zero ordinate linear-relation results from
Sections 1, 3.4, 3.5, and 4 of Seungki Kim and Phong Q. Nguyen, *On counterexamples to the Mertens
conjecture* (`arXiv:2502.21021v1`), formalized inside `namespace Papers.arxiv_2502_21021`.

## Main declarations

- `Papers.arxiv_2502_21021.pintzWitnessY`,
  `Papers.arxiv_2502_21021.saouterTeRieleWitnessY`,
  `Papers.arxiv_2502_21021.pintzWitnessY_mem_Icc`,
  `Papers.arxiv_2502_21021.saouterTeRieleWitnessY_mem_Icc`,
  `Papers.arxiv_2502_21021.mertens_isBigO_zero_free_and_disproof`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_exp_table2_sharp`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_exp_table1_sharp`,
  `Papers.arxiv_2502_21021.kotnik_vanDeLune_threshold_calibration`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_kotnik_vanDeLune_exact`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_kotnik_vanDeLune_and_ratio`,
  `Papers.arxiv_2502_21021.kim_nguyen_strictly_improves_prior_bounds`,
  `Papers.arxiv_2502_21021.exists_nat_squarefree_smallestMertensCounterexample_lt`:
  candidate ordinates in $[e^7, e^{50000}]$ and $[e^7, e^{100}]$, zero-free half-planes,
  Pintz and Saouter–te Riele upper-bound chains from certified Gaussian-sum evaluations (both on
  unit neighborhoods of the Table 1/2 display ordinates and at the display values themselves),
  Kotnik–van de Lune root calibration and exponent ratio $\in (26275, 26276)$, strict historical
  upper-bound comparison, and squarefree integer attainment.
- `Papers.arxiv_2502_21021.exp_add_two_mul_sqrt_damping_lt_exp_add_sqrt`,
  `Papers.arxiv_2502_21021.mertensQuotient_shift_and_persistence`,
  `Papers.arxiv_2502_21021.saouterTeRieleWitnessExcess`,
  `Papers.arxiv_2502_21021.saouterTeRieleWitnessExcess_def`,
  `Papers.arxiv_2502_21021.smallestMertensCounterexample_lt_tightened_at_kim_nguyen_witness`:
  damping-window comparison, two-sided $0.99\alpha$ persistence, and tightened upper bound at
  $y_{\mathrm{StR}}$ with excess $> 599994 \times 10^{-8}$.
- `Papers.arxiv_2502_21021.mertensIteratedLogGrowth_iff_limsup_ereal_pos`,
  `Papers.arxiv_2502_21021.mertensIteratedLogGrowth_gonek_kaczorowski_kotnik_chain`,
  `Papers.arxiv_2502_21021.hurst_limsup_and_liminf_ereal_mertensQuotient`,
  `Papers.arxiv_2502_21021.hurst_limsup_ereal_abs_mertensQuotient`,
  `Papers.arxiv_2502_21021.best_trudgian_limsup_ereal_abs_mertensQuotient`: `EReal` `limsup`
  characterization of $|q(x)| = \Omega((\log\log\log x)^\theta)$, Gonek–Kaczorowski–Kotnik chain,
  and Hurst / Best–Trudgian oscillation bounds.
- `Papers.arxiv_2502_21021.not_hasNoBoundedOrdinateRelation_iff`,
  `Papers.arxiv_2502_21021.riemannZetaOrdinateLinearIndependence_iff_hasNoBounded`,
  `Papers.arxiv_2502_21021.ordinate_linear_relations_and_kronecker_oscillation`: integer-relation
  characterizations of ordinate linear independence, $N = 1$ nonexistence, and conditional
  Kronecker oscillation under standard Lean axioms.

## Source correspondence

In `main.tex`:
- Abstract & Section 1 (`eq:mertens`, `eq:growth`, `eq:conj`, `eq:result`, historical bounds):
  `mertens_isBigO_zero_free_and_disproof`, `kotnik_vanDeLune_threshold_calibration`,
  `smallestMertensCounterexample_lt_kotnik_vanDeLune_exact`,
  `smallestMertensCounterexample_lt_kotnik_vanDeLune_and_ratio`,
  `kim_nguyen_strictly_improves_prior_bounds`.
- Section 3.4 (`fig:besthP`, `fig:besthStR`):
  `pintzWitnessY`, `saouterTeRieleWitnessY`, `pintzWitnessY_mem_Icc`,
  `saouterTeRieleWitnessY_mem_Icc`,
  `smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le`,
  `smallestMertensCounterexample_lt_exp_table2_sharp`,
  `smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le`,
  `smallestMertensCounterexample_lt_exp_table1_sharp`,
  `exists_nat_squarefree_smallestMertensCounterexample_lt`.
- Section 3.5 (Gaussian damping window and $0.99\alpha$ shift-persistence bound):
  `exp_add_two_mul_sqrt_damping_lt_exp_add_sqrt`, `mertensQuotient_shift_and_persistence`,
  `saouterTeRieleWitnessExcess`, `saouterTeRieleWitnessExcess_def`,
  `smallestMertensCounterexample_lt_tightened_at_kim_nguyen_witness`.
- Section 4.2 (`eq:q_conj` and Hurst oscillation): `mertensIteratedLogGrowth_iff_limsup_ereal_pos`,
  `mertensIteratedLogGrowth_gonek_kaczorowski_kotnik_chain`,
  `hurst_limsup_and_liminf_ereal_mertensQuotient`, `hurst_limsup_ereal_abs_mertensQuotient`.
- Section 4.3 (`eq:LI`, Best–Trudgian `limsup` bound, and ordinate linear independence):
  `best_trudgian_limsup_ereal_abs_mertensQuotient`, `not_hasNoBoundedOrdinateRelation_iff`,
  `riemannZetaOrdinateLinearIndependence_iff_hasNoBounded`,
  `ordinate_linear_relations_and_kronecker_oscillation`.

## Formalization notes

See `README.md#formalization-notes` (Note 2) regarding the external `Arb` numerical witness
evaluations in Section 3.4 (`hP`, `hStR`, `hStR_le`) and `README.md#axioms` for the three
allowlisted `PaperLib` `@[megatheorem]` dependencies used in the effective upper-bound and
oscillation deductions.
-/

public section

namespace Papers.arxiv_2502_21021

open ArithmeticFunction PaperLib.ArithmeticFunction
open scoped Asymptotics

/-! ### 1. Candidate Ordinates, Main Upper Bound, Kotnik–van de Lune Calibration, and Records -/

/-- Six-decimal rational candidate ordinate $y_{\mathrm{P}} = 2316046459031032843375257.362502$
reported in Table 1 (`fig:besthP`) of `arXiv:2502.21021v1` for Pintz's Gaussian-damped sum
$h_P(y)$. -/
@[expose]
noncomputable def pintzWitnessY : ℝ :=
  (2316046459031032843375257362502 / 10 ^ 6 : ℝ)

/-- Definitional unfolding of `pintzWitnessY`. -/
theorem pintzWitnessY_def :
    pintzWitnessY = (2316046459031032843375257362502 / 10 ^ 6 : ℝ) := rfl

/-- Six-decimal rational candidate ordinate $y_{\mathrm{StR}} = 19571878850562201959.215107$
reported in Table 2 (`fig:besthStR`) of `arXiv:2502.21021v1` for Saouter and te Riele's
Gaussian-damped sum $h_{\mathrm{StR}}(y)$. -/
@[expose]
noncomputable def saouterTeRieleWitnessY : ℝ :=
  (19571878850562201959215107 / 10 ^ 6 : ℝ)

/-- Definitional unfolding of `saouterTeRieleWitnessY`. -/
theorem saouterTeRieleWitnessY_def :
    saouterTeRieleWitnessY = (19571878850562201959215107 / 10 ^ 6 : ℝ) := rfl

private lemma exp_seven_lt_2187 : Real.exp 7 < 2187 := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h7]
  calc Real.exp 1 ^ 7 < 3 ^ 7 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
    _ = 2187 := by norm_num

private lemma two_pow_100_le_exp_100 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ 100 ≤ Real.exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
    _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num

private lemma two_pow_100_lt_exp_50000 : (2 : ℝ) ^ 100 < Real.exp 50000 :=
  two_pow_100_le_exp_100.trans_lt (Real.exp_lt_exp.mpr (by norm_num))

/-- Membership of `pintzWitnessY` in the valid Pintz interval $[e^7, e^{50000}]$. -/
theorem pintzWitnessY_mem_Icc : pintzWitnessY ∈ Set.Icc (Real.exp 7) (Real.exp 50000) := by
  refine ⟨?_, ?_⟩
  · exact exp_seven_lt_2187.le.trans (by rw [pintzWitnessY_def]; norm_num)
  · exact (by rw [pintzWitnessY_def]; norm_num : pintzWitnessY ≤ (2 : ℝ) ^ 100).trans
      two_pow_100_lt_exp_50000.le

/-- Membership of `saouterTeRieleWitnessY` in the valid Saouter–te Riele interval
$[e^7, e^{100}]$. -/
theorem saouterTeRieleWitnessY_mem_Icc :
    saouterTeRieleWitnessY ∈ Set.Icc (Real.exp 7) (Real.exp 100) := by
  refine ⟨?_, ?_⟩
  · exact exp_seven_lt_2187.le.trans (by rw [saouterTeRieleWitnessY_def]; norm_num)
  · exact (by rw [saouterTeRieleWitnessY_def]; norm_num :
      saouterTeRieleWitnessY ≤ (2 : ℝ) ^ 100).trans two_pow_100_le_exp_100

private lemma one_add_exp_neg_40_lt_abs_pintzSum {y : ℝ}
    (hP : pintzSum y < -(101 / 100 : ℝ)) :
    1 + Real.exp (-40) < |pintzSum y| := by
  have habs : (101 / 100 : ℝ) < |pintzSum y| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hexp : Real.exp (-40) < 1 / 100 := by
    have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have h40 : (100 : ℝ) < Real.exp 40 := by
      rw [show Real.exp 40 = Real.exp 10 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact lt_of_lt_of_le (by norm_num : (100 : ℝ) < 11 ^ 4)
        (pow_le_pow_left₀ (by norm_num) h10 4)
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h40
  linarith

private lemma excess_gt_at_saouterTeRieleWitnessY
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ)) :
    (599994 / 10 ^ 8 : ℝ) < |saouterTeRieleSum saouterTeRieleWitnessY| - (1 + 6 / 10 ^ 8 : ℝ) := by
  rw [abs_of_neg (by linarith)]; linarith

private lemma exp_four_and_six_bounds :
    (545981 / 10000 : ℝ) < Real.exp 4 ∧ Real.exp 4 < (545982 / 10000 : ℝ) ∧
      (4034287 / 10000 : ℝ) < Real.exp 6 ∧ Real.exp 6 < (4034289 / 10000 : ℝ) := by
  have he_lo : (27182818 / 10 ^ 7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (27182819 / 10 ^ 7 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he4]; exact lt_trans (by norm_num) (pow_lt_pow_left₀ he_lo (by norm_num) (by decide))
  · rw [he4]; exact lt_trans (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by decide)) (by norm_num)
  · rw [he6]; exact lt_trans (by norm_num) (pow_lt_pow_left₀ he_lo (by norm_num) (by decide))
  · rw [he6]; exact lt_trans (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by decide)) (by norm_num)

private lemma exp_exp_four_bounds :
    (514 / 100 : ℝ) * 10 ^ 23 < Real.exp (Real.exp 4) ∧
      Real.exp (Real.exp 4) < (515 / 100 : ℝ) * 10 ^ 23 := by
  obtain ⟨he4_lo, he4_hi, he6_lo, he6_hi⟩ := exp_four_and_six_bounds
  have he54_eq : Real.exp 54 = Real.exp 6 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  have hr_lo : (18185 / 10000 : ℝ) ≤ Real.exp (5981 / 10000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (5981 / 10000 : ℝ)) (by norm_num) 6
    exact le_trans (by norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]) hsum
  have hr_hi : Real.exp (5982 / 10000 : ℝ) ≤ (181885 / 100000 : ℝ) := by
    have hb := Real.exp_bound' (x := (5982 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by decide)
    exact hb.trans (by norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  refine ⟨?_, ?_⟩
  · have hsplit : Real.exp (545981 / 10000 : ℝ) = Real.exp 54 * Real.exp (5981 / 10000 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    refine lt_trans ?_ (Real.exp_lt_exp.mpr he4_lo)
    rw [hsplit, he54_eq]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) he6_lo.le 9) hr_lo
        (by norm_num) (pow_nonneg (Real.exp_pos 6).le 9))
  · have hsplit : Real.exp (545982 / 10000 : ℝ) = Real.exp 54 * Real.exp (5982 / 10000 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    refine lt_trans (Real.exp_lt_exp.mpr he4_hi) ?_
    rw [hsplit, he54_eq]
    exact lt_of_le_of_lt
      (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 6).le he6_hi.le 9) hr_hi
        (Real.exp_pos _).le (by norm_num))
      (by norm_num)

/-- Classical connection between power-law growth bounds $M(x) = O(x^\theta)$ on the Mertens
function and zero-free half-planes of $\zeta(s)$, specialized to `RiemannHypothesis` at
$\theta = 1 / 2 + \varepsilon$, together with the disproof `¬ MertensConjecture`. -/
theorem mertens_isBigO_zero_free_and_disproof :
    (∀ {θ : ℝ}, (mertens =O[Filter.atTop] fun x : ℝ ↦ x ^ θ) →
        ∀ {s : ℂ}, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) ∧
      ((∀ ε : ℝ, 0 < ε → mertens =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε)) →
        RiemannHypothesis) ∧
      (MertensConjecture → RiemannHypothesis) ∧
      ¬ MertensConjecture :=
  ⟨fun h _ hs hs1 ↦ riemannZeta_ne_zero_of_mertens_isBigO h hs hs1,
    riemannHypothesis_of_forall_pos_mertens_isBigO,
    (fun hM ↦ (riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le zero_le_one
      fun x hx ↦ by
        rw [one_mul]
        rcases eq_or_lt_of_le hx with rfl | hlt
        · simp [mertens_one]
        · exact (mertensConjecture_iff.mp hM x hlt).le).1),
    not_mertensConjecture⟩

/-- Saouter–te Riele upper-bound chain on the smallest Mertens counterexample $\mathfrak{x}$ for
any real candidate ordinate $y$ within distance $1$ of the Table 2 display value
$y_{\mathrm{StR}}$ (covering both the 6-decimal representative `saouterTeRieleWitnessY` and the
unrounded dyadic rational $x \cdot 2^{-30}$) satisfying $h_{\mathrm{StR}}(y) < -1.006$ and
$|h_{\mathrm{StR}}(y)| \le 1.1$:
$2500 < \mathfrak{x} < \exp(y + 2\sqrt{3 \times 10^{-9}\,y}) < \exp(1.9572 \times 10^{19}) <
\exp(1.96 \times 10^{19})$. -/
theorem smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le
    {y : ℝ} (hy : |y - saouterTeRieleWitnessY| ≤ 1)
    (hStR : saouterTeRieleSum y < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ)) :
    2500 < smallestMertensCounterexample ∧
      smallestMertensCounterexample <
        Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) ∧
      Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) <
        Real.exp ((19572 / 10000 : ℝ) * 10 ^ 19) ∧
      Real.exp ((19572 / 10000 : ℝ) * 10 ^ 19) <
        Real.exp ((196 / 100 : ℝ) * 10 ^ 19) := by
  have hy_bounds : saouterTeRieleWitnessY - 1 ≤ y ∧ y ≤ saouterTeRieleWitnessY + 1 := by
    have h := abs_sub_le_iff.mp hy
    constructor <;> linarith
  have hy_mem : y ∈ Set.Icc (Real.exp 7) (Real.exp 100) := by
    refine ⟨?_, ?_⟩
    · exact exp_seven_lt_2187.le.trans (by rw [saouterTeRieleWitnessY_def] at hy_bounds; linarith)
    · exact (by rw [saouterTeRieleWitnessY_def] at hy_bounds; linarith :
        y ≤ (2 : ℝ) ^ 100).trans two_pow_100_le_exp_100
  have hs : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hsqrt : Real.sqrt ((3 / 10 ^ 9 : ℝ) * y) ≤ 3 * 10 ^ 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 5)]
    exact Real.sqrt_le_sqrt (by rw [saouterTeRieleWitnessY_def] at hy_bounds; linarith)
  refine ⟨gt_2500_smallestMertensCounterexample nonempty_mertensCounterexampleSet,
    smallestMertensCounterexample_lt_of_saouterTeRieleSum hy_mem hs hStR_le,
    Real.exp_lt_exp.mpr ?_, Real.exp_lt_exp.mpr (by norm_num)⟩
  rw [saouterTeRieleWitnessY_def] at hy_bounds
  linarith

/-- Saouter–te Riele upper-bound chain on the smallest Mertens counterexample $\mathfrak{x}$ from
$h_{\mathrm{StR}}(y_{\mathrm{StR}}) < -1.006$ and $|h_{\mathrm{StR}}(y_{\mathrm{StR}})| \le 1.1$:
$2500 < \mathfrak{x} < \exp(y_{\mathrm{StR}} + 2\sqrt{3 \times 10^{-9}\,y_{\mathrm{StR}}})
< \exp(1.9572 \times 10^{19}) < \exp(1.96 \times 10^{19})$. -/
theorem smallestMertensCounterexample_lt_exp_table2_sharp
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    2500 < smallestMertensCounterexample ∧
      smallestMertensCounterexample <
        Real.exp (saouterTeRieleWitnessY +
          2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) ∧
      Real.exp (saouterTeRieleWitnessY +
          2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) <
        Real.exp ((19572 / 10000 : ℝ) * 10 ^ 19) ∧
      Real.exp ((19572 / 10000 : ℝ) * 10 ^ 19) <
        Real.exp ((196 / 100 : ℝ) * 10 ^ 19) :=
  smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le (by simp) hStR hStR_le

private lemma smallestMertensCounterexample_lt_exp_kim_nguyen_of_hStR
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample < Real.exp ((196 / 100 : ℝ) * 10 ^ 19) := by
  obtain ⟨_, h1, h2, h3⟩ := smallestMertensCounterexample_lt_exp_table2_sharp hStR hStR_le
  exact (h1.trans h2).trans h3

/-- Pintz upper-bound chain on the smallest Mertens counterexample $\mathfrak{x}$ for any real
candidate ordinate $y$ within distance $1$ of the Table 1 display value $y_{\mathrm{P}}$
(covering both the 6-decimal representative `pintzWitnessY` and the unrounded dyadic rational
$x \cdot 2^{-30}$) satisfying $h_P(y) < -1.01$:
$\mathfrak{x} < \exp(y + 2\sqrt{1.5 \times 10^{-6}\,y}) < \exp(2.3161 \times 10^{24}) <
\exp(2.32 \times 10^{24})$. -/
theorem smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le
    {y : ℝ} (hy : |y - pintzWitnessY| ≤ 1)
    (hP : pintzSum y < -(101 / 100 : ℝ)) :
    smallestMertensCounterexample <
        Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y)) ∧
      Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y)) <
        Real.exp ((23161 / 10000 : ℝ) * 10 ^ 24) ∧
      Real.exp ((23161 / 10000 : ℝ) * 10 ^ 24) <
        Real.exp ((232 / 100 : ℝ) * 10 ^ 24) := by
  have hy_bounds : pintzWitnessY - 1 ≤ y ∧ y ≤ pintzWitnessY + 1 := by
    have h := abs_sub_le_iff.mp hy
    constructor <;> linarith
  have hy_mem : y ∈ Set.Icc (Real.exp 7) (Real.exp 50000) := by
    refine ⟨?_, ?_⟩
    · exact exp_seven_lt_2187.le.trans (by rw [pintzWitnessY_def] at hy_bounds; linarith)
    · exact (by rw [pintzWitnessY_def] at hy_bounds; linarith :
        y ≤ (2 : ℝ) ^ 100).trans two_pow_100_lt_exp_50000.le
  have hsqrt : Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y) ≤ 3 * 10 ^ 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 9)]
    exact Real.sqrt_le_sqrt (by rw [pintzWitnessY_def] at hy_bounds; linarith)
  refine ⟨smallestMertensCounterexample_lt_of_pintzSum hy_mem
      (one_add_exp_neg_40_lt_abs_pintzSum hP),
    Real.exp_lt_exp.mpr ?_, Real.exp_lt_exp.mpr (by norm_num)⟩
  rw [pintzWitnessY_def] at hy_bounds
  linarith

/-- Pintz upper-bound chain on the smallest Mertens counterexample $\mathfrak{x}$ from
$h_P(y_{\mathrm{P}}) < -1.01$:
$\mathfrak{x} < \exp(y_{\mathrm{P}} + 2\sqrt{1.5 \times 10^{-6}\,y_{\mathrm{P}}})
< \exp(2.3161 \times 10^{24}) < \exp(2.32 \times 10^{24})$. -/
theorem smallestMertensCounterexample_lt_exp_table1_sharp
    (hP : pintzSum pintzWitnessY < -(101 / 100 : ℝ)) :
    smallestMertensCounterexample <
        Real.exp (pintzWitnessY + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * pintzWitnessY)) ∧
      Real.exp (pintzWitnessY + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * pintzWitnessY)) <
        Real.exp ((23161 / 10000 : ℝ) * 10 ^ 24) ∧
      Real.exp ((23161 / 10000 : ℝ) * 10 ^ 24) <
        Real.exp ((232 / 100 : ℝ) * 10 ^ 24) :=
  smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le (by simp) hP

/-- Calibration of Kotnik and van de Lune's heuristic threshold: on $(e^e, +\infty)$, the equation
$\frac{1}{2}\sqrt{\log\log\log x} = 1$ holds if and only if $x = \exp(\exp(\exp 4))$, with
$5.14 \times 10^{23} < \exp(\exp 4) < 5.15 \times 10^{23}$ and
$1 < \frac{1}{2}\sqrt{\log\log(5.15 \times 10^{23})} < 1.001$. -/
theorem kotnik_vanDeLune_threshold_calibration :
    (∀ x : ℝ, Real.exp (Real.exp 1) < x →
        ((1 / 2 : ℝ) * Real.sqrt (Real.log (Real.log (Real.log x))) = 1 ↔
          x = Real.exp (Real.exp (Real.exp 4)))) ∧
      (514 / 100 : ℝ) * 10 ^ 23 < Real.exp (Real.exp 4) ∧
      Real.exp (Real.exp 4) < (515 / 100 : ℝ) * 10 ^ 23 ∧
      (1 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.log ((515 / 100 : ℝ) * 10 ^ 23))) ∧
      (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.log ((515 / 100 : ℝ) * 10 ^ 23))) < 1001 / 1000 := by
  obtain ⟨hlo, hhi⟩ := exp_exp_four_bounds
  obtain ⟨he4_lo, _, he6_lo, _⟩ := exp_four_and_six_bounds
  have hlog2_gt4 : (4 : ℝ) < Real.log (Real.log ((515 / 100 : ℝ) * 10 ^ 23)) := by
    have hlog1 : Real.exp 4 < Real.log ((515 / 100 : ℝ) * 10 ^ 23) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hhi
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hlog1
  refine ⟨fun x hx ↦ ?_, hlo, hhi, ?_, ?_⟩
  · have hx_pos : 0 < x := (Real.exp_pos _).trans hx
    have hlog1 : Real.exp 1 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
    have hlog2 : 1 < Real.log (Real.log x) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlog1
    constructor
    · intro hroot
      have h3 : Real.log (Real.log (Real.log x)) = 4 := by
        have hsq := congrArg (· ^ 2) (by linarith :
          Real.sqrt (Real.log (Real.log (Real.log x))) = 2)
        rw [Real.sq_sqrt (Real.log_pos hlog2).le] at hsq; norm_num at hsq; exact hsq
      have h2 : Real.log (Real.log x) = Real.exp 4 := by
        rw [← h3, Real.exp_log (zero_lt_one.trans hlog2)]
      have h1 : Real.log x = Real.exp (Real.exp 4) := by
        rw [← h2, Real.exp_log ((Real.exp_pos 1).trans hlog1)]
      rw [← h1, Real.exp_log hx_pos]
    · rintro rfl
      rw [Real.log_exp, Real.log_exp, Real.log_exp,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · have hsqrt : (2 : ℝ) < Real.sqrt (Real.log (Real.log ((515 / 100 : ℝ) * 10 ^ 23))) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) hlog2_gt4
    linarith
  · have hexp55 : (515 / 100 : ℝ) * 10 ^ 23 < Real.exp 55 := by
      rw [show (55 : ℝ) = 6 * 9 + 1 by norm_num, Real.exp_add,
        show (6 * 9 : ℝ) = (9 : ℕ) * 6 by norm_num, Real.exp_nat_mul]
      exact lt_trans (by norm_num)
        (mul_lt_mul'' (pow_lt_pow_left₀ he6_lo (by norm_num) (by decide))
          Real.exp_one_gt_two (by norm_num) (by norm_num))
    have h55_lt : (55 : ℝ) < Real.exp (4 * (1001 / 1000 : ℝ) ^ 2) := by
      have hrem : (1 + 8 / 1000 : ℝ) ≤ Real.exp (4 * (1001 / 1000 : ℝ) ^ 2 - 4) := by
        linarith [Real.add_one_le_exp (4 * (1001 / 1000 : ℝ) ^ 2 - 4)]
      rw [show (4 * (1001 / 1000 : ℝ) ^ 2) = 4 + (4 * (1001 / 1000 : ℝ) ^ 2 - 4) by ring,
        Real.exp_add]
      exact lt_of_lt_of_le (by norm_num)
        (mul_le_mul he4_lo.le hrem (by norm_num) (Real.exp_pos 4).le)
    have hlog1 : Real.log ((515 / 100 : ℝ) * 10 ^ 23) < 55 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp55
    have hlog1_pos : 0 < Real.log ((515 / 100 : ℝ) * 10 ^ 23) :=
      Real.log_pos (by norm_num : (1 : ℝ) < (515 / 100 : ℝ) * 10 ^ 23)
    have hlog2 :
        Real.log (Real.log ((515 / 100 : ℝ) * 10 ^ 23)) < 4 * (1001 / 1000 : ℝ) ^ 2 := by
      simpa [Real.log_exp] using Real.log_lt_log hlog1_pos (hlog1.trans h55_lt)
    have hsqrt : Real.sqrt (Real.log (Real.log ((515 / 100 : ℝ) * 10 ^ 23))) <
        2 * (1001 / 1000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 * (1001 / 1000 : ℝ))]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    linarith

/-- Kim and Nguyen's upper bound $\mathfrak{x} < \exp(1.96 \times 10^{19})$ (from
$h_{\mathrm{StR}}(y_{\mathrm{StR}}) < -1.006$ and $|h_{\mathrm{StR}}(y_{\mathrm{StR}})| \le 1.1$)
lies strictly below the exact unrounded Kotnik–van de Lune root $\exp(\exp(\exp 4))$. -/
theorem smallestMertensCounterexample_lt_kotnik_vanDeLune_exact
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample < Real.exp (Real.exp (Real.exp 4)) :=
  (smallestMertensCounterexample_lt_exp_kim_nguyen_of_hStR hStR hStR_le).trans
    (Real.exp_lt_exp.mpr (lt_trans (by norm_num) exp_exp_four_bounds.1))

/-- Comparison of $\mathfrak{x}$ (under $h_{\mathrm{StR}}(y_{\mathrm{StR}}) < -1.006$ and
$|h_{\mathrm{StR}}(y_{\mathrm{StR}})| \le 1.1$) with Kotnik and van de Lune's conjectured magnitude
$\exp(5.15 \times 10^{23})$ together with the exact exponent improvement factor
$(5.15 \times 10^{23}) / (1.96 \times 10^{19}) \in (26275, 26276)$. -/
theorem smallestMertensCounterexample_lt_kotnik_vanDeLune_and_ratio
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample < Real.exp ((515 / 100 : ℝ) * 10 ^ 23) ∧
      (26275 : ℝ) < ((515 / 100 : ℝ) * 10 ^ 23) / ((196 / 100 : ℝ) * 10 ^ 19) ∧
      ((515 / 100 : ℝ) * 10 ^ 23) / ((196 / 100 : ℝ) * 10 ^ 19) < 26276 :=
  ⟨(smallestMertensCounterexample_lt_exp_kim_nguyen_of_hStR hStR hStR_le).trans
      (Real.exp_lt_exp.mpr (by norm_num)),
    by norm_num, by norm_num⟩

/-- Historical upper-bound chain on the smallest counterexample $\mathfrak{x}$ to Mertens's
conjecture: Kim–Nguyen ($\exp(1.96 \times 10^{19})$, given
$h_{\mathrm{StR}}(y_{\mathrm{StR}}) < -1.006$ and $|h_{\mathrm{StR}}(y_{\mathrm{StR}})| \le 1.1$)
strictly improves upon Kim–Rozmarynowycz ($\exp(1.017 \times 10^{29})$), Saouter–te Riele
($\exp(1.004 \times 10^{33})$), Kotnik–te Riele ($\exp(1.59 \times 10^{40})$), and Odlyzko–te
Riele / Pintz ($\exp(3.21 \times 10^{64})$). -/
theorem kim_nguyen_strictly_improves_prior_bounds
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample < Real.exp ((196 / 100 : ℝ) * 10 ^ 19) ∧
      Real.exp ((196 / 100 : ℝ) * 10 ^ 19) < Real.exp ((1017 / 1000 : ℝ) * 10 ^ 29) ∧
      Real.exp ((1017 / 1000 : ℝ) * 10 ^ 29) < Real.exp ((1004 / 1000 : ℝ) * 10 ^ 33) ∧
      Real.exp ((1004 / 1000 : ℝ) * 10 ^ 33) < Real.exp ((159 / 100 : ℝ) * 10 ^ 40) ∧
      Real.exp ((159 / 100 : ℝ) * 10 ^ 40) < Real.exp ((321 / 100 : ℝ) * 10 ^ 64) :=
  ⟨smallestMertensCounterexample_lt_exp_kim_nguyen_of_hStR hStR hStR_le,
    Real.exp_lt_exp.mpr (by norm_num),
    Real.exp_lt_exp.mpr (by norm_num), Real.exp_lt_exp.mpr (by norm_num),
    Real.exp_lt_exp.mpr (by norm_num)⟩

/-- Given $h_{\mathrm{StR}}(y_{\mathrm{StR}}) < -1.006$ and
$|h_{\mathrm{StR}}(y_{\mathrm{StR}})| \le 1.1$, the smallest counterexample $\mathfrak{x}$ to
Mertens's conjecture is attained at a squarefree integer
$N \in (2500, \exp(1.96 \times 10^{19}))$ satisfying $N < M_{\mathbb{N}}(N)^2$. -/
theorem exists_nat_squarefree_smallestMertensCounterexample_lt
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    ∃ N : ℕ, Squarefree N ∧ 2500 < N ∧ smallestMertensCounterexample = (N : ℝ) ∧
      (N : ℝ) < Real.exp ((196 / 100 : ℝ) * 10 ^ 19) ∧
      (N : ℤ) < mertensNat N ^ 2 := by
  obtain ⟨N, hsq, h2500, heq, hsq_lt⟩ :=
    exists_nat_squarefree_smallestMertensCounterexample_gt_2500
  exact ⟨N, hsq, h2500, heq,
    heq ▸ smallestMertensCounterexample_lt_exp_kim_nguyen_of_hStR hStR hStR_le, hsq_lt⟩

/-! ### 2. Gaussian Damping Comparison, Shift Persistence, and Tightened $0.99\alpha$ Bound -/

/-- Strict comparison of Gaussian-damped counterexample localization windows for every $y > 0$:
$\exp(y + 2\sqrt{3 \times 10^{-9}\,y}) < \exp(y + 2\sqrt{1.5 \times 10^{-6}\,y}) <
\exp(y + \sqrt{y})$. -/
theorem exp_add_two_mul_sqrt_damping_lt_exp_add_sqrt {y : ℝ} (hy : 0 < y) :
    Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) <
        Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y)) ∧
      Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y)) <
        Real.exp (y + Real.sqrt y) := by
  refine ⟨Real.exp_lt_exp.mpr ?_, Real.exp_lt_exp.mpr ?_⟩
  · have hlt : Real.sqrt ((3 / 10 ^ 9 : ℝ) * y) < Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y) :=
      Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right (by norm_num) hy)
    linarith
  · have hrewrite : 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y) =
        Real.sqrt (6 / 10 ^ 6 : ℝ) * Real.sqrt y := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / (2 * 10 ^ 6)),
        show (6 / 10 ^ 6 : ℝ) = 4 * (3 / (2 * 10 ^ 6)) by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    have hlt1 : Real.sqrt (6 / 10 ^ 6 : ℝ) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (6 / 10 ^ 6 : ℝ) < 1)
    linarith [hrewrite, mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hy) hlt1]

/-- Unified shift and two-sided $0.99\alpha$-persistence inequalities for the Mertens function
$M(x)$ and normalized quotient $q(x) = M(x) x^{-1/2}$ whenever $1 < x$, $0 < \alpha$, and
$1 + \alpha \le |q(x)|$: forward/backward step bounds $|M(x \pm n)| \ge |M(x)| - n$, normalized
shift lower bounds on $|q(x \pm n)|$, and strict two-sided counterexample persistence
$|q(x \pm n)| > 1$ for all $n \le 0.99\alpha x^{1/2}$. -/
theorem mertensQuotient_shift_and_persistence {x α : ℝ} (hx : 1 < x) (hα : 0 < α)
    (hq : 1 + α ≤ |mertensQuotient x|) :
    (∀ n : ℕ, |mertens x| - (n : ℝ) ≤ |mertens (x + n)|) ∧
      (∀ n : ℕ, (n : ℝ) ≤ x → |mertens x| - (n : ℝ) ≤ |mertens (x - n)|) ∧
      (∀ n : ℕ,
        (1 - (n : ℝ) / (x + n)) ^ (1 / 2 : ℝ) * (1 + α) - (n : ℝ) / (x + n) ^ (1 / 2 : ℝ) ≤
          |mertensQuotient (x + n)|) ∧
      (∀ n : ℕ, (n : ℝ) < x →
        (1 + (n : ℝ) / (x - n)) ^ (1 / 2 : ℝ) * (1 + α) - (n : ℝ) / (x - n) ^ (1 / 2 : ℝ) ≤
          |mertensQuotient (x - n)|) ∧
      (∀ n : ℕ, (n : ℝ) ≤ (99 / 100 : ℝ) * α * x ^ (1 / 2 : ℝ) →
        1 < x - (n : ℝ) ∧ 1 < |mertensQuotient (x + n)| ∧ 1 < |mertensQuotient (x - n)|) :=
  ⟨abs_mertens_sub_le_abs_mertens_add_natCast (zero_lt_one.trans hx).le,
    fun _ hn ↦ abs_mertens_sub_le_abs_mertens_sub_natCast hn,
    le_abs_mertensQuotient_add_natCast hx hq,
    fun _ hn ↦ le_abs_mertensQuotient_sub_natCast hq hn,
    fun _ hn ↦ by
      have hx2500 : (2500 : ℝ) < x := by
        by_contra h
        exact (abs_mertensQuotient_lt_one_of_le_2500 hx (not_lt.mp h)).not_ge (by linarith)
      have h50 : (50 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
        have hsq : ((50 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 50 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [← hsq]
        exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      exact one_lt_abs_mertensQuotient_add_and_sub hx hα (by norm_num) (by norm_num)
        (by linarith) hq hn⟩

/-- Saouter–te Riele threshold excess
$\alpha = |h_{\mathrm{StR}}(y_{\mathrm{StR}})| - (1 + 6 \times 10^{-8})$ at the candidate ordinate
$y_{\mathrm{StR}}$. -/
@[expose]
noncomputable def saouterTeRieleWitnessExcess : ℝ :=
  |saouterTeRieleSum saouterTeRieleWitnessY| - (1 + 6 / 10 ^ 8 : ℝ)

/-- Definitional unfolding of `saouterTeRieleWitnessExcess`. -/
theorem saouterTeRieleWitnessExcess_def :
    saouterTeRieleWitnessExcess =
      |saouterTeRieleSum saouterTeRieleWitnessY| - (1 + 6 / 10 ^ 8 : ℝ) := rfl

/-- Instantiation of the $0.99\alpha$-persistence tightened upper bound on $\mathfrak{x}$ at the
candidate ordinate $y_{\mathrm{StR}}$ under $h_{\mathrm{StR}}(y_{\mathrm{StR}}) < -1.006$ and
$|h_{\mathrm{StR}}(y_{\mathrm{StR}})| \le 1.1$, together with the strict excess bound
$\alpha > 599994 \times 10^{-8}$. -/
theorem smallestMertensCounterexample_lt_tightened_at_kim_nguyen_witness
    (hStR : saouterTeRieleSum saouterTeRieleWitnessY < -(1006 / 1000 : ℝ))
    (hStR_le : |saouterTeRieleSum saouterTeRieleWitnessY| ≤ (11 / 10 : ℝ)) :
    0 < saouterTeRieleWitnessExcess ∧
      smallestMertensCounterexample <
        Real.exp (saouterTeRieleWitnessY +
            2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) -
          (99 / 100 : ℝ) * saouterTeRieleWitnessExcess *
            Real.exp (saouterTeRieleWitnessY / 2 +
              Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) ∧
      Real.exp (saouterTeRieleWitnessY +
            2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) -
          (99 / 100 : ℝ) * saouterTeRieleWitnessExcess *
            Real.exp (saouterTeRieleWitnessY / 2 +
              Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) <
        Real.exp (saouterTeRieleWitnessY +
            2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) -
          (99 / 100 : ℝ) * (599994 / 10 ^ 8 : ℝ) *
            Real.exp (saouterTeRieleWitnessY / 2 +
              Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)) := by
  have hα_gt : (599994 / 10 ^ 8 : ℝ) < saouterTeRieleWitnessExcess := by
    rw [saouterTeRieleWitnessExcess_def]; exact excess_gt_at_saouterTeRieleWitnessY hStR
  have hα_pos : 0 < saouterTeRieleWitnessExcess := lt_trans (by norm_num) hα_gt
  have hs : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum saouterTeRieleWitnessY| := by
    rw [saouterTeRieleWitnessExcess_def] at hα_pos; linarith
  set E : ℝ :=
    Real.exp (saouterTeRieleWitnessY / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_gt : (40200 : ℝ) < E := by
    have hadd := Real.add_one_le_exp (saouterTeRieleWitnessY / 2 +
      Real.sqrt ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY))
    have hy_gt : (80400 : ℝ) < saouterTeRieleWitnessY := by
      rw [saouterTeRieleWitnessY_def]; norm_num
    dsimp only [E]; linarith [Real.sqrt_nonneg ((3 / 10 ^ 9 : ℝ) * saouterTeRieleWitnessY)]
  have hmod : 200 * (saouterTeRieleWitnessExcess + 1) ≤ saouterTeRieleWitnessExcess * E := by
    nlinarith
  refine ⟨hα_pos, ?_, by nlinarith⟩
  have htight := smallestMertensCounterexample_lt_tightened_of_saouterTeRieleSum
    saouterTeRieleWitnessY_mem_Icc hs hStR_le
    (by rw [← saouterTeRieleWitnessExcess_def]; exact hmod)
  rwa [← saouterTeRieleWitnessExcess_def] at htight

/-! ### 3. Growth Order Conjectures and Asymptotic `limsup` / `liminf` Oscillation Records -/

private lemma rpow_iteratedLog_pos {x : ℝ} (hx : Real.exp (Real.exp 1) < x) (θ : ℝ) :
    0 < (Real.log (Real.log (Real.log x))) ^ θ := by
  have hlog1 : Real.exp 1 < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hlog2 : 1 < Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlog1
  exact Real.rpow_pos_of_pos (Real.log_pos hlog2) θ

/-- Extended-real `Filter.limsup` characterization of the iterated-logarithm growth conjecture
$|q(x)| = \Omega((\log\log\log x)^\theta)$: `MertensIteratedLogGrowth θ` holds if and only if
$\limsup_{x \to \infty} |q(x)| / (\log\log\log x)^\theta > 0$ in `EReal`. -/
theorem mertensIteratedLogGrowth_iff_limsup_ereal_pos (θ : ℝ) :
    MertensIteratedLogGrowth θ ↔
      (0 : EReal) <
        Filter.limsup
          (fun x : ℝ ↦
            ((|mertensQuotient x| / (Real.log (Real.log (Real.log x))) ^ θ : ℝ) : EReal))
          Filter.atTop := by
  rw [mertensIteratedLogGrowth_iff]
  set u : ℝ → EReal := fun x ↦
    ((|mertensQuotient x| / (Real.log (Real.log (Real.log x))) ^ θ : ℝ) : EReal)
  constructor
  · rintro ⟨c, hc_pos, hX⟩
    have hfreq : ∃ᶠ x in Filter.atTop, (c : EReal) ≤ u x :=
      Filter.frequently_atTop.mpr fun X ↦ by
        obtain ⟨x, hxX, hx_ee, hcx⟩ := hX X
        refine ⟨x, hxX, EReal.coe_le_coe_iff.mpr
          ((le_div_iff₀ (rpow_iteratedLog_pos hx_ee θ)).mpr ?_)⟩
        simpa [mul_comm] using hcx
    exact (EReal.coe_pos.mpr hc_pos).trans_le (Filter.le_limsup_of_frequently_le' hfreq)
  · intro hpos
    have hex_c : ∃ c : ℝ, 0 < c ∧ (c : EReal) < Filter.limsup u Filter.atTop := by
      generalize hL : Filter.limsup u Filter.atTop = L at hpos ⊢
      induction L using EReal.rec with
      | bot => exact absurd hpos (not_lt.mpr bot_le)
      | coe r =>
        have hr : 0 < r := EReal.coe_pos.mp hpos
        exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩
      | top => exact ⟨1, one_pos, EReal.coe_lt_top 1⟩
    obtain ⟨c, hc_pos, hc_lt⟩ := hex_c
    have hfreq : ∃ᶠ x in Filter.atTop, (c : EReal) < u x :=
      Filter.frequently_lt_of_lt_limsup (hu := by isBoundedDefault) hc_lt
    refine ⟨c, hc_pos, fun X ↦ ?_⟩
    obtain ⟨x, hxmax, hlt⟩ :=
      Filter.frequently_atTop.mp hfreq (max X (Real.exp (Real.exp 1) + 1))
    have hx_ee : Real.exp (Real.exp 1) < x := by
      linarith [le_max_right X (Real.exp (Real.exp 1) + 1)]
    exact ⟨x, (le_max_left _ _).trans hxmax, hx_ee,
      ((lt_div_iff₀ (rpow_iteratedLog_pos hx_ee θ)).mp (EReal.coe_lt_coe_iff.mp hlt)).le⟩

/-- Implication chain among the surviving iterated-logarithm growth conjectures for
$q(x) = M(x) x^{-1/2}$: Gonek / Ng ($\theta = 5/4$) implies Kaczorowski ($\theta = 1$), which
implies Kotnik–van de Lune ($\theta = 1/2$), which implies unboundedness of $|q(x)|$ on
$(1, +\infty)$ and refutes `MertensConjecture`. -/
theorem mertensIteratedLogGrowth_gonek_kaczorowski_kotnik_chain :
    (MertensIteratedLogGrowth (5 / 4) → MertensIteratedLogGrowth 1) ∧
      (MertensIteratedLogGrowth 1 → MertensIteratedLogGrowth (1 / 2)) ∧
      (MertensIteratedLogGrowth (1 / 2) →
        (∀ B : ℝ, ∃ x : ℝ, 1 < x ∧ B < |mertensQuotient x|) ∧ ¬ MertensConjecture) :=
  ⟨fun h ↦ h.mono (by norm_num), fun h ↦ h.mono (by norm_num),
    fun h ↦ h.unbounded_and_not_mertensConjecture (by norm_num)⟩

/-- Hurst's asymptotic oscillation bounds for the normalized Mertens quotient
$q(x) = M(x) x^{-1/2}$ in extended-real `Filter.limsup` and `Filter.liminf` form:
$\limsup_{x \to \infty} q(x) \ge 1.826054$ and $\liminf_{x \to \infty} q(x) \le -1.837625$. -/
theorem hurst_limsup_and_liminf_ereal_mertensQuotient :
    (((1826054 / 10 ^ 6 : ℝ) : EReal) ≤
        Filter.limsup (fun x : ℝ ↦ (mertensQuotient x : EReal)) Filter.atTop) ∧
      (Filter.liminf (fun x : ℝ ↦ (mertensQuotient x : EReal)) Filter.atTop ≤
        ((-(1837625 / 10 ^ 6 : ℝ)) : EReal)) := by
  refine ⟨Filter.le_limsup_of_frequently_le' (Filter.frequently_atTop.mpr fun X ↦ ?_),
    Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun X ↦ ?_)⟩
  · obtain ⟨x, hx, hq⟩ := exists_ge_mertensQuotient_ge_hurst X
    exact ⟨x, hx, EReal.coe_le_coe_iff.mpr hq⟩
  · obtain ⟨x, hx, hq⟩ := exists_ge_mertensQuotient_le_hurst X
    exact ⟨x, hx, EReal.coe_le_coe_iff.mpr hq⟩

/-- Hurst's absolute oscillation bound $\limsup_{x \to \infty} |q(x)| \ge 1.837625$ in `EReal`. -/
theorem hurst_limsup_ereal_abs_mertensQuotient :
    (((1837625 / 10 ^ 6 : ℝ) : EReal) ≤
      Filter.limsup (fun x : ℝ ↦ (↑|mertensQuotient x| : EReal)) Filter.atTop) := by
  refine Filter.le_limsup_of_frequently_le' (Filter.frequently_atTop.mpr fun X ↦ ?_)
  obtain ⟨x, hx, hq⟩ := exists_ge_mertensQuotient_le_hurst X
  have habs : (1837625 / 10 ^ 6 : ℝ) ≤ |mertensQuotient x| :=
    (by linarith : (1837625 / 10 ^ 6 : ℝ) ≤ -mertensQuotient x).trans (neg_le_abs _)
  exact ⟨x, hx, EReal.coe_le_coe_iff.mpr habs⟩

/-- Best and Trudgian's asymptotic oscillation lower bound
$\limsup_{x \to \infty} |q(x)| \ge 1.6383$ in `EReal`. -/
theorem best_trudgian_limsup_ereal_abs_mertensQuotient :
    (((16383 / 10 ^ 4 : ℝ) : EReal) ≤
      Filter.limsup (fun x : ℝ ↦ (↑|mertensQuotient x| : EReal)) Filter.atTop) :=
  (EReal.coe_le_coe_iff.mpr (by norm_num)).trans hurst_limsup_ereal_abs_mertensQuotient

/-! ### 4. Ordinate Linear Relations and Conditional Kronecker Oscillation -/

/-- Negation characterization of `HasNoBoundedOrdinateRelation N B`: failure of bounded-height
linear independence is equivalent to the existence of a nonzero integer vector
$c \in \mathbb{Z}^N$ with $|c_i| \le B$ satisfying $\sum_{i < N} c_i \tau_i = 0$. -/
theorem not_hasNoBoundedOrdinateRelation_iff {N B : ℕ} :
    ¬ HasNoBoundedOrdinateRelation N B ↔
      ∃ c : Fin N → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (B : ℤ)) ∧
        ∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0 := by
  rw [hasNoBoundedOrdinateRelation_iff]
  push Not
  exact exists_congr fun c ↦ by tauto

/-- Global rational linear independence of the positive critical-line ordinates of $\zeta(s)$ is
equivalent to `HasNoBoundedOrdinateRelation N B` holding for every dimension $N$ and height bound
$B$. -/
theorem riemannZetaOrdinateLinearIndependence_iff_hasNoBounded :
    RiemannZetaOrdinateLinearIndependence ↔
      ∀ N B : ℕ, HasNoBoundedOrdinateRelation N B := by
  refine ⟨fun h N B ↦ h.hasNoBoundedOrdinateRelation N B, fun h ↦ ?_⟩
  rw [riemannZetaOrdinateLinearIndependence_iff_forall_int]
  intro N c hsum
  let B : ℕ := Finset.univ.sup fun i : Fin N ↦ (c i).natAbs
  have hB : ∀ i : Fin N, |c i| ≤ (B : ℤ) := fun i ↦ by
    rw [← Int.natCast_natAbs]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin N ↦ (c j).natAbs) (Finset.mem_univ i))
  exact hasNoBoundedOrdinateRelation_iff.mp (h N B) c hB hsum

/-- Combined summary of ordinate linear-relation theory and Kronecker oscillation:
equivalence between `RiemannZetaOrdinateLinearIndependence` and nonexistence of nontrivial integer
relations $\sum_{i < N} c_i \tau_i = 0$, bounded-height `HasNoBoundedOrdinateRelation`,
$N = 1$ nonexistence, and conditional Kronecker oscillation of `mertensTrigSum`. -/
theorem ordinate_linear_relations_and_kronecker_oscillation :
    (RiemannZetaOrdinateLinearIndependence ↔
        ¬ ∃ (N : ℕ) (c : Fin N → ℤ),
          c ≠ 0 ∧ ∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0) ∧
      (RiemannZetaOrdinateLinearIndependence → ∀ N B : ℕ, HasNoBoundedOrdinateRelation N B) ∧
      (∀ B : ℕ, HasNoBoundedOrdinateRelation 1 B) ∧
      (RiemannHypothesis → RiemannZetaOrdinateLinearIndependence →
        ∀ (N : ℝ) {ε : ℝ}, 0 < ε → ∀ Y : ℝ,
          (∃ y₁ > Y, 2 * (∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) - ε <
              mertensTrigSum N y₁) ∧
            (∃ y₂ > Y, mertensTrigSum N y₂ <
              -(2 * ∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) + ε)) := by
  refine ⟨?_, fun h N B ↦ h.hasNoBoundedOrdinateRelation N B, hasNoBoundedOrdinateRelation_one,
    fun hRH hLI N _ hε Y ↦ exists_gt_mertensTrigSum_gt_and_lt hRH hLI N hε Y⟩
  rw [riemannZetaOrdinateLinearIndependence_iff_forall_int]; push Not
  exact forall_congr' fun N ↦ forall_congr' fun c ↦ by tauto

end Papers.arxiv_2502_21021
