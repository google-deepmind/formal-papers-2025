module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhamid Moussaoui, "Novel Perturbed
   b-Metric and Perturbed Extended b-Metric Spaces with Banach-Type Fixed Point Theorem",
   arXiv:2512.21341v2, https://arxiv.org/abs/2512.21341v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.InducedTopology
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2512_21341.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-!
# Examples of $b$-Metric, Extended $b$-Metric, and Perturbed Spaces

This module formalizes all five illustrative examples from Abdelhamid Moussaoui, *Novel Perturbed
b-Metric and Perturbed Extended b-Metric Spaces with Banach-Type Fixed Point Theorem*
(`arXiv:2512.21341v2`), including separating proofs showing that perturbed distances need not
satisfy the unperturbed $b$-metric or extended $b$-metric axioms:

1. **Discontinuous $b$-metric on $\mathbb{N}^+ \cup \{+\infty\}$**: `nawabLiteralDist` (disproving
   `BMetric.IsBMetric s` for every $s \in \mathbb{R}$, including $s = 3$, for the literal formula
   in `sn-article.tex:206-213`) and `nawabDiscontDist` (with $s = 3$, witnessing failure at
   $s = 2$ and discontinuity in its induced topology, both as a $b$-metric and as an extended
   $b$-metric).
2. **Kamran–Samreen–Ul Ain three-point extended $b$-metric**: `kamranThreePtZeta` and
   `kamranThreePtDist` on `Fin 3` (`isExtendedBMetric_kamranThreePt`).
3. **Samreen–Kamran–Postolache polynomial extended $b$-metric**: `samreenZeta` and `samreenDist`
   on $\mathbb{N}^+$ (`isExtendedBMetric_samreen`).
4. **Perturbed extended $b$-metric on $C([a, b], \mathbb{R})$**: `continuousMapPerturbedDist` and
   `continuousMapPerturbation` on `C(Set.Icc a b, ℝ)`, proving
   `isPerturbedExtendedBMetric_continuousMap` and `not_isExtendedBMetric_continuousMap` for
   $a \le b$.
5. **Perturbed $b$-metric on $\ell^p(\mathbb{R})$ ($0 < p < 1$)**: `lpPerturbedDist` and
   `lpPerturbation` on `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`, proving
   `isPerturbedBMetric_lp` with constant $s = 2^{1/p}$ and `not_isBMetric_lp`.

## Main declarations

- `Papers.arxiv_2512_21341.nawabLiteralDist`,
  `Papers.arxiv_2512_21341.not_isBMetric_three_nawabLiteralDist`,
  `Papers.arxiv_2512_21341.not_isBMetric_nawabLiteralDist`,
  `Papers.arxiv_2512_21341.nawabDiscontDist`,
  `Papers.arxiv_2512_21341.isBMetric_three_nawabDiscontDist`,
  `Papers.arxiv_2512_21341.not_isBMetric_two_nawabDiscontDist`,
  `Papers.arxiv_2512_21341.not_continuous_nawabDiscontDist`.
- `Papers.arxiv_2512_21341.kamranThreePtZeta`,
  `Papers.arxiv_2512_21341.kamranThreePtDist`,
  `Papers.arxiv_2512_21341.isExtendedBMetric_kamranThreePt`.
- `Papers.arxiv_2512_21341.samreenZeta`,
  `Papers.arxiv_2512_21341.samreenDist`,
  `Papers.arxiv_2512_21341.isExtendedBMetric_samreen`.
- `Papers.arxiv_2512_21341.continuousMapPerturbation`,
  `Papers.arxiv_2512_21341.continuousMapPerturbedDist`,
  `Papers.arxiv_2512_21341.isPerturbedExtendedBMetric_continuousMap`,
  `Papers.arxiv_2512_21341.not_isExtendedBMetric_continuousMap`.
- `Papers.arxiv_2512_21341.lpPerturbation`,
  `Papers.arxiv_2512_21341.lpExactDist`,
  `Papers.arxiv_2512_21341.lpPerturbedDist`,
  `Papers.arxiv_2512_21341.isPerturbedBMetric_lp`,
  `Papers.arxiv_2512_21341.not_isBMetric_lp`.

## Source correspondence

- `sn-article.tex`:
  - Section 1 (`sn-article.tex:202-284`):
    - Example 1 (`sn-article.tex:202-216`, citing Hussain et al. 2012): `nawabLiteralDist`,
      `not_isBMetric_three_nawabLiteralDist`, `not_isBMetric_nawabLiteralDist`,
      `nawabDiscontDist`, `isBMetric_three_nawabDiscontDist`,
      `not_isBMetric_two_nawabDiscontDist`, `not_continuous_nawabDiscontDist`.
    - Example 2 (`sn-article.tex:249-267`, citing Kamran et al. 2017): `kamranThreePtZeta`,
      `kamranThreePtDist`, `isExtendedBMetric_kamranThreePt`.
    - Example 3 (`sn-article.tex:268-284`, citing Samreen et al. 2018): `samreenZeta`,
      `samreenDist`, `isExtendedBMetric_samreen`.
  - Section 2 (`sn-article.tex:383-569`):
    - Example 4 (`sn-article.tex:383-432`): `continuousMapPerturbation`,
      `continuousMapPerturbedDist`, `isPerturbedExtendedBMetric_continuousMap`,
      `not_isExtendedBMetric_continuousMap`.
    - Example 5 (`sn-article.tex:512-569`): `lpPerturbation`, `lpExactDist`, `lpPerturbedDist`,
      `isPerturbedBMetric_lp`, `not_isBMetric_lp`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2512_21341

/-! ### Example 1: Discontinuous $b$-Metric on $\mathbb{N}^+ \cup \{+\infty\}$ -/

section NawabExample

attribute [local instance] Classical.propDecidable

/-- Reciprocal map on $\mathbb{N}^+ \cup \{+\infty\}$ (`Option ℕ+`), sending $n \mapsto 1/n$ and
$+\infty \mapsto 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def optionPNatRecip : Option ℕ+ → ℝ
  | some n => 1 / (n : ℝ)
  | none => 0

private lemma optionPNatRecip_nonneg (x : Option ℕ+) : 0 ≤ optionPNatRecip x := by
  cases x with
  | none => simp [optionPNatRecip]
  | some n =>
    dsimp [optionPNatRecip]
    positivity

private lemma optionPNatRecip_le_one (x : Option ℕ+) : optionPNatRecip x ≤ 1 := by
  cases x with
  | none => simp [optionPNatRecip]
  | some n =>
    dsimp [optionPNatRecip]
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.2
    exact div_le_one_of_le₀ hn (by positivity)

private lemma optionPNatRecip_inj : Function.Injective optionPNatRecip := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some n =>
      dsimp [optionPNatRecip] at hxy
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
  | some m =>
    cases y with
    | none =>
      dsimp [optionPNatRecip] at hxy
      have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      linarith
    | some n =>
      dsimp [optionPNatRecip] at hxy
      have hinv : ((m : ℝ))⁻¹ = ((n : ℝ))⁻¹ := by simpa [one_div] using hxy
      have hmn_r : (m : ℝ) = (n : ℝ) := inv_injective hinv
      have hmn : (m : ℕ) = (n : ℕ) := by exact_mod_cast hmn_r
      exact congrArg some (Subtype.ext hmn)

/-- Predicate asserting that an element of $\mathbb{N}^+ \cup \{+\infty\}$ is either $+\infty$ or
an even positive integer. -/
@[expose, nolint defsWithUnderscore]
def isEvenOrTop : Option ℕ+ → Prop
  | none => True
  | some n => Even (n : ℕ)

/-- Predicate asserting that two elements of `Option ℕ+` are both odd positive integers. -/
@[expose, nolint defsWithUnderscore]
def isOddPair : Option ℕ+ → Option ℕ+ → Prop
  | some m, some n => Odd (m : ℕ) ∧ Odd (n : ℕ)
  | _, _ => False

private lemma optionPNatRecip_le_half_of_isEvenOrTop {x : Option ℕ+} (hx : isEvenOrTop x) :
    optionPNatRecip x ≤ 1 / 2 := by
  cases x with
  | none => norm_num [optionPNatRecip]
  | some n =>
    dsimp [isEvenOrTop] at hx
    rcases hx with ⟨k, hk⟩
    have hnpos : 0 < (n : ℕ) := n.2
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ≤ (n : ℕ) := by omega
      exact_mod_cast this
    dsimp [optionPNatRecip]
    exact one_div_le_one_div_of_le (by norm_num) hn2

/-- The literal piecewise function $d_s$ on $\mathbb{N}^+ \cup \{+\infty\}$ (`Option ℕ+`) as
written in `sn-article.tex:206-213`, taking value $|1/i - 1/j|$ whenever $i, j$ are both even or
at least one of $i, j$ equals $+\infty$ (with $1/(+\infty) = 0$), $5$ when $i, j$ are distinct odd
positive integers, and $2$ otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nawabLiteralDist (x y : Option ℕ+) : ℝ :=
  if x = y then 0
  else if (isEvenOrTop x ∧ isEvenOrTop y) ∨ x = none ∨ y = none then
    |optionPNatRecip x - optionPNatRecip y|
  else if isOddPair x y then 5
  else 2

/-- Definitional unfolding of `nawabLiteralDist`. -/
lemma nawabLiteralDist_def (x y : Option ℕ+) :
    nawabLiteralDist x y =
      if x = y then 0
      else if (isEvenOrTop x ∧ isEvenOrTop y) ∨ x = none ∨ y = none then
        |optionPNatRecip x - optionPNatRecip y|
      else if isOddPair x y then 5
      else 2 := rfl

/-- The literal formula `nawabLiteralDist` (`sn-article.tex:206-213`) fails the $b$-metric
inequality for **every** $s \in \mathbb{R}$: along odd pairs $(2k+1, 2k+3, +\infty)$,
$d_s(2k+1, 2k+3) = 5$ while $d_s(2k+1, +\infty) + d_s(+\infty, 2k+3) =
\frac{1}{2k+1} + \frac{1}{2k+3} \to 0$. -/
theorem not_isBMetric_nawabLiteralDist (s : ℝ) : ¬ BMetric.IsBMetric s nawabLiteralDist := by
  intro hbm
  have hs1 : 1 ≤ s := hbm.one_le
  obtain ⟨k, hk⟩ := exists_nat_gt s
  let m : ℕ+ := ⟨2 * k + 1, by omega⟩
  let n : ℕ+ := ⟨2 * k + 3, by omega⟩
  have htri := hbm.triangle (some m) (some n) none
  have hodd_m : Odd (m : ℕ) := ⟨k, rfl⟩
  have hodd_n : Odd (n : ℕ) := ⟨k + 1, by dsimp [n]; omega⟩
  have hmn : nawabLiteralDist (some m) (some n) = 5 := by
    have hne : (some m : Option ℕ+) ≠ some n := by
      intro h
      have hval : 2 * k + 1 = 2 * k + 3 := congrArg PNat.val (Option.some.inj h)
      omega
    simp [nawabLiteralDist, hne, isEvenOrTop, isOddPair, hodd_m, hodd_n, Nat.not_even_iff_odd]
  have hm_none : nawabLiteralDist (some m) none = 1 / ((2 * k + 1 : ℕ) : ℝ) := by
    simp only [nawabLiteralDist, optionPNatRecip, m, reduceCtorEq, ↓reduceIte, or_true, sub_zero]
    exact abs_of_nonneg (by positivity)
  have hnone_n : nawabLiteralDist none (some n) = 1 / ((2 * k + 3 : ℕ) : ℝ) := by
    simp only [nawabLiteralDist, optionPNatRecip, n, reduceCtorEq, ↓reduceIte, or_true, true_or,
      zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    rfl
  rw [hmn, hm_none, hnone_n] at htri
  have hm_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) := by positivity
  have hle_inv : 1 / ((2 * k + 3 : ℕ) : ℝ) ≤ 1 / ((2 * k + 1 : ℕ) : ℝ) := by
    refine one_div_le_one_div_of_le hm_pos ?_
    exact_mod_cast (show 2 * k + 1 ≤ 2 * k + 3 by omega)
  have htwo_div : 2 / ((2 * k + 1 : ℕ) : ℝ) =
      1 / ((2 * k + 1 : ℕ) : ℝ) + 1 / ((2 * k + 1 : ℕ) : ℝ) := by ring
  have hsum_le : 1 / ((2 * k + 1 : ℕ) : ℝ) + 1 / ((2 * k + 3 : ℕ) : ℝ) ≤
      2 / ((2 * k + 1 : ℕ) : ℝ) := by linarith
  have hs_mul : s * (1 / ((2 * k + 1 : ℕ) : ℝ) + 1 / ((2 * k + 3 : ℕ) : ℝ)) ≤
      s * (2 / ((2 * k + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (zero_le_one.trans hs1)
  have hk_lt : (s : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hprod_lt : s * (2 / ((2 * k + 1 : ℕ) : ℝ)) < 2 := by
    rw [mul_div_assoc', div_lt_iff₀ hm_pos]
    linarith
  linarith

/-- In particular, `nawabLiteralDist` fails the $b$-metric inequality for $s = 3$ (already at
$(1, 3, +\infty)$, where $5 > 3 (1 + 1/3) = 4$). -/
theorem not_isBMetric_three_nawabLiteralDist : ¬ BMetric.IsBMetric 3 nawabLiteralDist :=
  not_isBMetric_nawabLiteralDist 3

/-- Discontinuous Hussain–Dorić–Kadelburg–Radenović (2012, Example 1.2) $b$-metric on
$\mathbb{N}^+ \cup \{+\infty\}$ (`Option ℕ+`): $d(i, j) = |1/i - 1/j|$ when both
$i, j \in 2\mathbb{N}^+ \cup \{+\infty\}$, $d(i, +\infty) = d(+\infty, i) = 1$ for odd $i$,
$d(i, j) = 5$ for distinct odd $i, j$, and $d(i, j) = 2$ for distinct mixed-parity integers. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nawabDiscontDist (x y : Option ℕ+) : ℝ :=
  if x = y then 0
  else if isEvenOrTop x ∧ isEvenOrTop y then |optionPNatRecip x - optionPNatRecip y|
  else if x = none ∨ y = none then 1
  else if isOddPair x y then 5
  else 2

/-- Definitional unfolding of `nawabDiscontDist`. -/
lemma nawabDiscontDist_def (x y : Option ℕ+) :
    nawabDiscontDist x y =
      if x = y then 0
      else if isEvenOrTop x ∧ isEvenOrTop y then |optionPNatRecip x - optionPNatRecip y|
      else if x = none ∨ y = none then 1
      else if isOddPair x y then 5
      else 2 := rfl

private lemma nawabDiscontDist_nonneg (x y : Option ℕ+) : 0 ≤ nawabDiscontDist x y := by
  dsimp [nawabDiscontDist]
  split_ifs <;> positivity

private lemma nawabDiscontDist_symm (x y : Option ℕ+) :
    nawabDiscontDist x y = nawabDiscontDist y x := by
  dsimp [nawabDiscontDist]
  by_cases hxy : x = y
  · simp [hxy]
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte]
    by_cases hev : isEvenOrTop x ∧ isEvenOrTop y
    · simp [hev, abs_sub_comm]
    · have hev' : ¬ (isEvenOrTop y ∧ isEvenOrTop x) := fun h ↦ hev ⟨h.2, h.1⟩
      simp only [hev, hev', ↓reduceIte]
      by_cases hnone : x = none ∨ y = none
      · have hnone' : y = none ∨ x = none := Or.symm hnone
        simp [hnone, hnone']
      · have hnone' : ¬ (y = none ∨ x = none) := fun h ↦ hnone (Or.symm h)
        simp only [hnone, hnone', ↓reduceIte]
        have hodd : isOddPair x y ↔ isOddPair y x := by
          cases x <;> cases y <;> simp [isOddPair, and_comm]
        by_cases ho : isOddPair x y
        · simp [ho, hodd.mp ho]
        · simp [ho, mt hodd.mpr ho]

private lemma nawabDiscontDist_ge_one_of_ne_of_not_even {x y : Option ℕ+} (hxy : x ≠ y)
    (hne : ¬ (isEvenOrTop x ∧ isEvenOrTop y)) : 1 ≤ nawabDiscontDist x y := by
  dsimp [nawabDiscontDist]
  simp only [hxy, hne, ↓reduceIte]
  split_ifs <;> norm_num

private lemma abs_recip_sub_le_nawabDiscontDist (x y : Option ℕ+) :
    |optionPNatRecip x - optionPNatRecip y| ≤ nawabDiscontDist x y := by
  dsimp [nawabDiscontDist]
  split_ifs with hxy hev
  · simp [hxy]
  · exact le_rfl
  · have h1 := optionPNatRecip_nonneg x
    have h2 := optionPNatRecip_le_one x
    have h3 := optionPNatRecip_nonneg y
    have h4 := optionPNatRecip_le_one y
    rw [abs_le]
    constructor <;> linarith
  · have h1 := optionPNatRecip_nonneg x
    have h2 := optionPNatRecip_le_one x
    have h3 := optionPNatRecip_nonneg y
    have h4 := optionPNatRecip_le_one y
    rw [abs_le]
    constructor <;> linarith
  · have h1 := optionPNatRecip_nonneg x
    have h2 := optionPNatRecip_le_one x
    have h3 := optionPNatRecip_nonneg y
    have h4 := optionPNatRecip_le_one y
    rw [abs_le]
    constructor <;> linarith

/-- The discontinuous Hussain et al. $b$-metric `nawabDiscontDist` satisfies the $b$-metric
axioms with coefficient $s = 3$. -/
theorem isBMetric_three_nawabDiscontDist : BMetric.IsBMetric 3 nawabDiscontDist := by
  refine BMetric.isBMetric_iff.mpr ⟨by norm_num, nawabDiscontDist_nonneg, fun x y ↦ ?_,
    nawabDiscontDist_symm, fun x y z ↦ ?_⟩
  · constructor
    · intro h
      by_contra hxy
      simp only [nawabDiscontDist, hxy, ↓reduceIte] at h
      split_ifs at h with hev
      · exact hxy (optionPNatRecip_inj (sub_eq_zero.mp (abs_eq_zero.mp h)))
      · norm_num at h
      · norm_num at h
      · norm_num at h
    · rintro rfl
      simp [nawabDiscontDist]
  · by_cases hxy : x = y
    · subst hxy
      have hself : nawabDiscontDist x x = 0 := by simp [nawabDiscontDist]
      rw [hself]
      linarith [nawabDiscontDist_nonneg x z, nawabDiscontDist_nonneg z x]
    · by_cases hev : isEvenOrTop x ∧ isEvenOrTop y
      · have hdxy : nawabDiscontDist x y = |optionPNatRecip x - optionPNatRecip y| := by
          simp [nawabDiscontDist, hxy, hev]
        by_cases hevz : isEvenOrTop z
        · calc
            nawabDiscontDist x y = |optionPNatRecip x - optionPNatRecip y| := hdxy
            _ ≤ |optionPNatRecip x - optionPNatRecip z| +
                  |optionPNatRecip z - optionPNatRecip y| := abs_sub_le _ _ _
            _ ≤ nawabDiscontDist x z + nawabDiscontDist z y :=
                  add_le_add (abs_recip_sub_le_nawabDiscontDist x z)
                    (abs_recip_sub_le_nawabDiscontDist z y)
            _ ≤ 3 * (nawabDiscontDist x z + nawabDiscontDist z y) := by
                  linarith [nawabDiscontDist_nonneg x z, nawabDiscontDist_nonneg z y]
        · have hxz_ne : x ≠ z := fun h ↦ hevz (h ▸ hev.1)
          have hzy_ne : z ≠ y := fun h ↦ hevz (h.symm ▸ hev.2)
          have h1 : 1 ≤ nawabDiscontDist x z :=
            nawabDiscontDist_ge_one_of_ne_of_not_even hxz_ne (fun h ↦ hevz h.2)
          have h2 : 1 ≤ nawabDiscontDist z y :=
            nawabDiscontDist_ge_one_of_ne_of_not_even hzy_ne (fun h ↦ hevz h.1)
          have hbound : nawabDiscontDist x y ≤ 1 / 2 := by
            rw [hdxy, abs_le]
            have hx0 := optionPNatRecip_nonneg x
            have hx1 := optionPNatRecip_le_half_of_isEvenOrTop hev.1
            have hy0 := optionPNatRecip_nonneg y
            have hy1 := optionPNatRecip_le_half_of_isEvenOrTop hev.2
            constructor <;> linarith
          linarith
      · by_cases hxz : x = z
        · subst hxz
          have hself : nawabDiscontDist x x = 0 := by simp [nawabDiscontDist]
          rw [hself]
          linarith [nawabDiscontDist_nonneg x y]
        · by_cases hzy : z = y
          · subst hzy
            have hself : nawabDiscontDist z z = 0 := by simp [nawabDiscontDist]
            rw [hself]
            linarith [nawabDiscontDist_nonneg x z]
          · by_cases hodd_xy : isOddPair x y
            · have hnot_ev_x : ¬ isEvenOrTop x := by
                cases x with
                | none => simp [isOddPair] at hodd_xy
                | some m =>
                  cases y with
                  | none => simp [isOddPair] at hodd_xy
                  | some n =>
                    simp only [isOddPair] at hodd_xy
                    simp only [isEvenOrTop, Nat.not_even_iff_odd]
                    exact hodd_xy.1
              have hnot_ev_y : ¬ isEvenOrTop y := by
                cases x with
                | none => simp [isOddPair] at hodd_xy
                | some m =>
                  cases y with
                  | none => simp [isOddPair] at hodd_xy
                  | some n =>
                    simp only [isOddPair] at hodd_xy
                    simp only [isEvenOrTop, Nat.not_even_iff_odd]
                    exact hodd_xy.2
              have h1 : 1 ≤ nawabDiscontDist x z :=
                nawabDiscontDist_ge_one_of_ne_of_not_even hxz (fun h ↦ hnot_ev_x h.1)
              have h2 : 1 ≤ nawabDiscontDist z y :=
                nawabDiscontDist_ge_one_of_ne_of_not_even hzy (fun h ↦ hnot_ev_y h.2)
              have hdxy_le : nawabDiscontDist x y ≤ 5 := by
                dsimp [nawabDiscontDist]
                split_ifs <;> norm_num
              linarith
            · have hdxy_le : nawabDiscontDist x y ≤ 2 := by
                dsimp [nawabDiscontDist]
                simp only [hxy, hev, hodd_xy, ↓reduceIte]
                split_ifs <;> norm_num
              have hor : ¬ (isEvenOrTop x ∧ isEvenOrTop z) ∨ ¬ (isEvenOrTop z ∧ isEvenOrTop y) := by
                by_contra hboth
                push Not at hboth
                exact hev ⟨hboth.1.1, hboth.2.2⟩
              rcases hor with hxz_even | hzy_even
              · have h1 : 1 ≤ nawabDiscontDist x z :=
                  nawabDiscontDist_ge_one_of_ne_of_not_even hxz hxz_even
                linarith [nawabDiscontDist_nonneg z y]
              · have h2 : 1 ≤ nawabDiscontDist z y :=
                  nawabDiscontDist_ge_one_of_ne_of_not_even hzy hzy_even
                linarith [nawabDiscontDist_nonneg x z]

/-- In particular, `nawabDiscontDist` is an extended $b$-metric with constant control function
$\zeta \equiv 3$ that fails to be continuous (Remark 2, `sn-article.tex:198-199`). -/
theorem isExtendedBMetric_three_nawabDiscontDist :
    IsExtendedBMetric (fun _ _ ↦ 3) nawabDiscontDist :=
  isExtendedBMetric_of_isBMetric isBMetric_three_nawabDiscontDist

/-- The discontinuous $b$-metric `nawabDiscontDist` fails the $b$-metric triangle inequality
for $s = 2$ at $(1, 3, +\infty)$, where $5 > 2 (1 + 1) = 4$. -/
theorem not_isBMetric_two_nawabDiscontDist : ¬ BMetric.IsBMetric 2 nawabDiscontDist := by
  intro hbm
  have htri := hbm.triangle (some 1) (some ⟨3, by decide⟩) none
  have hodd1 : Odd (1 : ℕ) := by decide
  have hodd3 : Odd (3 : ℕ) := by decide
  have h13 : nawabDiscontDist (some 1) (some ⟨3, by decide⟩) = 5 := by
    simp [nawabDiscontDist, isEvenOrTop, isOddPair, hodd1, hodd3]
  have h1none : nawabDiscontDist (some 1) none = 1 := by
    simp [nawabDiscontDist, isEvenOrTop]
  have hnone3 : nawabDiscontDist none (some ⟨3, by decide⟩) = 1 := by
    simp [nawabDiscontDist, isEvenOrTop, hodd3, Nat.not_even_iff_odd]
  rw [h13, h1none, hnone3] at htri
  norm_num at htri

/-- The $b$-metric `nawabDiscontDist` is not continuous with respect to its induced topology:
$x_n = 2(n+1) \to +\infty$, yet $d(2(n+1), 1) = 2 \not\to 1 = d(+\infty, 1)$. -/
theorem not_continuous_nawabDiscontDist :
    ¬ @Continuous (Option ℕ+ × Option ℕ+) ℝ
      (@instTopologicalSpaceProd _ _
        (BMetric.inducedTopology nawabDiscontDist)
        (BMetric.inducedTopology nawabDiscontDist)) _
      (Function.uncurry nawabDiscontDist) := by
  intro hcont
  let inst : TopologicalSpace (Option ℕ+) := BMetric.inducedTopology nawabDiscontDist
  let seq : ℕ → Option ℕ+ := fun n ↦ some ⟨2 * (n + 1), by omega⟩
  have hconv : BMetric.ConvergesTo nawabDiscontDist seq none := by
    rw [BMetric.convergesTo_iff]
    have heq : (fun n ↦ nawabDiscontDist (seq n) none) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
      ext n
      have hev : isEvenOrTop (seq n) ∧ isEvenOrTop none := ⟨⟨n + 1, by dsimp [seq]; ring⟩, trivial⟩
      have hne : seq n ≠ none := by simp [seq]
      have hval : nawabDiscontDist (seq n) none =
          |optionPNatRecip (seq n) - optionPNatRecip none| := by
        simp [nawabDiscontDist, hne, hev]
      rw [hval]
      dsimp [seq, optionPNatRecip]
      have hpos : (0 : ℝ) < (2 * (n + 1) : ℕ) := by positivity
      rw [sub_zero, abs_of_pos (one_div_pos.mpr hpos)]
      push_cast
      field_simp
    rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.mul h0)
  have htend_top : Tendsto seq atTop (@nhds (Option ℕ+) inst none) :=
    (isBMetric_three_nawabDiscontDist.tendsto_inducedTopology_iff_convergesTo).mpr hconv
  have htend_pair : Tendsto (fun n ↦ (seq n, (some 1 : Option ℕ+))) atTop
      (@nhds (Option ℕ+ × Option ℕ+) (@instTopologicalSpaceProd _ _ inst inst)
        (none, (some 1 : Option ℕ+))) := by
    rw [@nhds_prod_eq _ _ inst inst]
    exact htend_top.prodMk tendsto_const_nhds
  have hlim1 : Tendsto (fun n ↦ nawabDiscontDist (seq n) (some 1)) atTop
      (nhds (nawabDiscontDist none (some 1))) := by
    change Tendsto (Function.uncurry nawabDiscontDist ∘ fun n ↦ (seq n, some 1)) atTop
      (nhds (Function.uncurry nawabDiscontDist (none, some 1)))
    exact (@Continuous.tendsto (Option ℕ+ × Option ℕ+) ℝ
      (@instTopologicalSpaceProd _ _ inst inst) _
      (Function.uncurry nawabDiscontDist) hcont (none, some 1)).comp htend_pair
  have hconst : (fun n ↦ nawabDiscontDist (seq n) (some 1)) = fun _ ↦ (2 : ℝ) := by
    ext n
    have hne : seq n ≠ some 1 := by
      intro h
      have hval : 2 * (n + 1) = 1 := congrArg PNat.val (Option.some.inj h)
      omega
    have hnot_even : ¬ (isEvenOrTop (seq n) ∧ isEvenOrTop (some 1)) := by
      simp [seq, isEvenOrTop]
    have hnot_none : ¬ (seq n = none ∨ (some 1 : Option ℕ+) = none) := by
      simp [seq]
    have hnot_odd : ¬ isOddPair (seq n) (some 1) := by
      simp [seq, isOddPair]
    simp only [nawabDiscontDist, hne, hnot_even, hnot_none, hnot_odd, ↓reduceIte]
  have hval_none : nawabDiscontDist none (some 1) = 1 := by
    simp [nawabDiscontDist, isEvenOrTop]
  rw [hconst, hval_none] at hlim1
  have h12 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h12

end NawabExample

/-! ### Example 2: Finite Three-Point Extended $b$-Metric Space -/

section KamranThreePtExample

/-- Control function $\zeta(v, \omega) = 1 + v + \omega$ on $\{1, 2, 3\}$ (`Fin 3` shifted by
$+1$). -/
@[expose, nolint defsWithUnderscore]
def kamranThreePtZeta (v ω : Fin 3) : ℝ :=
  1 + ((v : ℕ) + 1 : ℝ) + ((ω : ℕ) + 1 : ℝ)

/-- Definitional unfolding of `kamranThreePtZeta`. -/
lemma kamranThreePtZeta_def (v ω : Fin 3) :
    kamranThreePtZeta v ω = 1 + ((v : ℕ) + 1 : ℝ) + ((ω : ℕ) + 1 : ℝ) := rfl

/-- Distance function $d_\zeta$ on $\{1, 2, 3\}$ (`Fin 3`) from Kamran et al. (2017) with
$d_\zeta(1, 2) = 80$, $d_\zeta(1, 3) = 1000$, and $d_\zeta(2, 3) = 600$. -/
@[expose, nolint defsWithUnderscore]
def kamranThreePtDist (v ω : Fin 3) : ℝ :=
  if v = ω then 0
  else if (v = 0 ∧ ω = 1) ∨ (v = 1 ∧ ω = 0) then 80
  else if (v = 0 ∧ ω = 2) ∨ (v = 2 ∧ ω = 0) then 1000
  else 600

/-- Definitional unfolding of `kamranThreePtDist`. -/
lemma kamranThreePtDist_def (v ω : Fin 3) :
    kamranThreePtDist v ω =
      if v = ω then 0
      else if (v = 0 ∧ ω = 1) ∨ (v = 1 ∧ ω = 0) then 80
      else if (v = 0 ∧ ω = 2) ∨ (v = 2 ∧ ω = 0) then 1000
      else 600 := rfl

/-- The pair `(kamranThreePtZeta, kamranThreePtDist)` defines an extended $b$-metric on
`Fin 3`. -/
theorem isExtendedBMetric_kamranThreePt :
    IsExtendedBMetric kamranThreePtZeta kamranThreePtDist := by
  refine isExtendedBMetric_iff.mpr ⟨fun v ω ↦ ?_, fun v ω ↦ ?_, fun v ω ↦ ?_, fun v ω ↦ ?_,
    fun v ω z ↦ ?_⟩
  · fin_cases v <;> fin_cases ω <;> norm_num [kamranThreePtZeta]
  · fin_cases v <;> fin_cases ω <;> norm_num [kamranThreePtDist]
  · fin_cases v <;> fin_cases ω <;> norm_num [kamranThreePtDist]
  · fin_cases v <;> fin_cases ω <;> norm_num [kamranThreePtDist]
  · fin_cases v <;> fin_cases ω <;> fin_cases z <;>
      norm_num [kamranThreePtZeta, kamranThreePtDist]

end KamranThreePtExample

/-! ### Example 3: Samreen–Kamran–Postolache Extended $b$-Metric on $\mathbb{N}^+$ -/

section SamreenExample

/-- Control function $\zeta(v, \omega) = |v - \omega|^3$ ($v \neq \omega$) and $1$ ($v = \omega$)
on $\mathbb{N}^+$. -/
@[expose, nolint defsWithUnderscore]
def samreenZeta (v ω : ℕ+) : ℝ :=
  if v = ω then 1 else |(v : ℝ) - (ω : ℝ)| ^ (3 : ℕ)

/-- Definitional unfolding of `samreenZeta`. -/
lemma samreenZeta_def (v ω : ℕ+) :
    samreenZeta v ω = if v = ω then 1 else |(v : ℝ) - (ω : ℝ)| ^ (3 : ℕ) := rfl

/-- Distance function $d_\zeta(v, \omega) = (v - \omega)^4$ on $\mathbb{N}^+$. -/
@[expose, nolint defsWithUnderscore]
def samreenDist (v ω : ℕ+) : ℝ :=
  ((v : ℝ) - (ω : ℝ)) ^ (4 : ℕ)

/-- Definitional unfolding of `samreenDist`. -/
lemma samreenDist_def (v ω : ℕ+) :
    samreenDist v ω = ((v : ℝ) - (ω : ℝ)) ^ (4 : ℕ) := rfl

private lemma int_abs_le_pow_four (m n : ℕ+) :
    |(m : ℝ) - (n : ℝ)| ≤ ((m : ℝ) - (n : ℝ)) ^ (4 : ℕ) := by
  by_cases hmn : m = n
  · subst hmn; simp
  · have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      have hm_ne_n : (m : ℕ) ≠ (n : ℕ) := fun h ↦ hmn (Subtype.ext h)
      have hne : ((m : ℕ) : ℤ) ≠ ((n : ℕ) : ℤ) := by exact_mod_cast hm_ne_n
      have habs : (1 : ℤ) ≤ |((m : ℕ) : ℤ) - ((n : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast habs
    have hpow : |(m : ℝ) - (n : ℝ)| ^ (1 : ℕ) ≤ |(m : ℝ) - (n : ℝ)| ^ (4 : ℕ) :=
      pow_le_pow_right₀ hge1 (by norm_num)
    have hsq : ((m : ℝ) - (n : ℝ)) ^ 2 = |(m : ℝ) - (n : ℝ)| ^ 2 := (sq_abs _).symm
    calc
      |(m : ℝ) - (n : ℝ)| = |(m : ℝ) - (n : ℝ)| ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ |(m : ℝ) - (n : ℝ)| ^ (4 : ℕ) := hpow
      _ = (|(m : ℝ) - (n : ℝ)| ^ 2) ^ 2 := by ring
      _ = (((m : ℝ) - (n : ℝ)) ^ 2) ^ 2 := by rw [hsq]
      _ = ((m : ℝ) - (n : ℝ)) ^ (4 : ℕ) := by ring

/-- The pair `(samreenZeta, samreenDist)` defines an extended $b$-metric on $\mathbb{N}^+$. -/
theorem isExtendedBMetric_samreen : IsExtendedBMetric samreenZeta samreenDist := by
  refine isExtendedBMetric_iff.mpr ⟨fun v ω ↦ ?_, fun v ω ↦ ?_, fun v ω ↦ ?_, fun v ω ↦ ?_,
    fun v ω z ↦ ?_⟩
  · dsimp [samreenZeta]
    split_ifs with hvω
    · exact le_rfl
    · have hge1 : (1 : ℝ) ≤ |(v : ℝ) - (ω : ℝ)| := by
        have hv_ne_ω : (v : ℕ) ≠ (ω : ℕ) := fun h ↦ hvω (Subtype.ext h)
        have hne : ((v : ℕ) : ℤ) ≠ ((ω : ℕ) : ℤ) := by exact_mod_cast hv_ne_ω
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      exact one_le_pow₀ hge1
  · dsimp [samreenDist]
    positivity
  · constructor
    · intro h
      dsimp [samreenDist] at h
      have hsub : (v : ℝ) - (ω : ℝ) = 0 := (pow_eq_zero_iff (by norm_num)).mp h
      have hnat : (v : ℕ) = (ω : ℕ) := by exact_mod_cast sub_eq_zero.mp hsub
      exact Subtype.ext hnat
    · rintro rfl
      simp [samreenDist]
  · dsimp [samreenDist]
    ring
  · by_cases hvz : v = z
    · subst hvz
      simp only [samreenDist, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have h1 : 0 ≤ samreenZeta v v := by simp [samreenZeta]
      have h2 : 0 ≤ ((v : ℝ) - (ω : ℝ)) ^ (4 : ℕ) := by positivity
      have h3 : 0 ≤ ((ω : ℝ) - (v : ℝ)) ^ (4 : ℕ) := by positivity
      positivity
    · have hζ : samreenZeta v z = |(v : ℝ) - (z : ℝ)| ^ (3 : ℕ) := by
        simp [samreenZeta, hvz]
      have hsq : ((v : ℝ) - (z : ℝ)) ^ 2 = |(v : ℝ) - (z : ℝ)| ^ 2 := (sq_abs _).symm
      have hd_eq : samreenDist v z =
          |(v : ℝ) - (z : ℝ)| ^ (3 : ℕ) * |(v : ℝ) - (z : ℝ)| := by
        dsimp [samreenDist]
        calc
          ((v : ℝ) - (z : ℝ)) ^ (4 : ℕ) = (((v : ℝ) - (z : ℝ)) ^ 2) ^ 2 := by ring
          _ = (|(v : ℝ) - (z : ℝ)| ^ 2) ^ 2 := by rw [hsq]
          _ = |(v : ℝ) - (z : ℝ)| ^ (3 : ℕ) * |(v : ℝ) - (z : ℝ)| := by ring
      have htri : |(v : ℝ) - (z : ℝ)| ≤ |(v : ℝ) - (ω : ℝ)| + |(ω : ℝ) - (z : ℝ)| :=
        abs_sub_le _ _ _
      have h4 : |(v : ℝ) - (ω : ℝ)| + |(ω : ℝ) - (z : ℝ)| ≤
          samreenDist v ω + samreenDist ω z :=
        add_le_add (int_abs_le_pow_four v ω) (int_abs_le_pow_four ω z)
      rw [hζ, hd_eq]
      exact mul_le_mul_of_nonneg_left (htri.trans h4) (by positivity)

end SamreenExample

/-! ### Example 4: Perturbed Extended $b$-Metric on $C([a, b], \mathbb{R})$ -/

section ContinuousMapExample

/-- Perturbation mapping $\hbar(v, \omega) = \sup_{t \in [a, b]} (|v(t)|^2 + |\omega(t)|^2)$ on
$C([a, b], \mathbb{R})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousMapPerturbation {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) : ℝ :=
  ⨆ t : Set.Icc a b, (|v t| ^ 2 + |ω t| ^ 2)

/-- Definitional unfolding of `continuousMapPerturbation`. -/
lemma continuousMapPerturbation_def {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) :
    continuousMapPerturbation v ω = ⨆ t : Set.Icc a b, (|v t| ^ 2 + |ω t| ^ 2) := rfl

/-- Perturbed distance $\mathcal{D}_\zeta(v, \omega) = \sup_{t \in [a, b]} |v(t) - \omega(t)|^2 +
\sup_{t \in [a, b]} (|v(t)|^2 + |\omega(t)|^2)$ on $C([a, b], \mathbb{R})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousMapPerturbedDist {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) : ℝ :=
  (⨆ t : Set.Icc a b, |v t - ω t| ^ 2) + continuousMapPerturbation v ω

/-- Definitional unfolding of `continuousMapPerturbedDist`. -/
lemma continuousMapPerturbedDist_def {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) :
    continuousMapPerturbedDist v ω =
      (⨆ t : Set.Icc a b, |v t - ω t| ^ 2) + continuousMapPerturbation v ω := rfl

private lemma bddAbove_sq_sub {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) :
    BddAbove (Set.range fun t : Set.Icc a b ↦ |v t - ω t| ^ 2) := by
  have hcont : Continuous (fun t : Set.Icc a b ↦ |v t - ω t| ^ 2) :=
    ((v.continuous.sub ω.continuous).abs).pow 2
  exact (isCompact_range hcont).bddAbove

private lemma bddAbove_sq_add {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) :
    BddAbove (Set.range fun t : Set.Icc a b ↦ |v t| ^ 2 + |ω t| ^ 2) := by
  have hcont : Continuous (fun t : Set.Icc a b ↦ |v t| ^ 2 + |ω t| ^ 2) :=
    ((v.continuous.abs).pow 2).add ((ω.continuous.abs).pow 2)
  exact (isCompact_range hcont).bddAbove

private lemma continuousMapPerturbation_nonneg {a b : ℝ} (v ω : C(Set.Icc a b, ℝ)) :
    0 ≤ continuousMapPerturbation v ω := by
  dsimp [continuousMapPerturbation]
  by_cases hne : Nonempty (Set.Icc a b)
  · obtain ⟨t₀⟩ := hne
    exact le_ciSup_of_le (bddAbove_sq_add v ω) t₀ (by positivity)
  · rw [not_nonempty_iff] at hne
    simp

/-- On $C([a, b], \mathbb{R})$, `continuousMapPerturbedDist` is a perturbed extended $b$-metric
with respect to `continuousMapPerturbation` and constant control function $\zeta \equiv 2$,
with exact distance $d_\zeta(v, \omega) = \sup_{t \in [a, b]} |v(t) - \omega(t)|^2$. -/
theorem isPerturbedExtendedBMetric_continuousMap {a b : ℝ} :
    IsPerturbedExtendedBMetric (fun _ _ ↦ 2)
      (@continuousMapPerturbedDist a b) (@continuousMapPerturbation a b) := by
  have hexact : ∀ v ω : C(Set.Icc a b, ℝ),
      exactDist (@continuousMapPerturbedDist a b) (@continuousMapPerturbation a b) v ω =
        ⨆ t : Set.Icc a b, |v t - ω t| ^ 2 := by
    intro v ω
    simp [exactDist_apply, continuousMapPerturbedDist]
  have hexact_nonneg : ∀ v ω : C(Set.Icc a b, ℝ),
      0 ≤ exactDist (@continuousMapPerturbedDist a b) (@continuousMapPerturbation a b) v ω := by
    intro v ω
    rw [hexact]
    by_cases hne : Nonempty (Set.Icc a b)
    · obtain ⟨t₀⟩ := hne
      exact le_ciSup_of_le (bddAbove_sq_sub v ω) t₀ (by positivity)
    · rw [not_nonempty_iff] at hne
      simp
  refine isPerturbedExtendedBMetric_iff.mpr ⟨fun v ω ↦ ?_, continuousMapPerturbation_nonneg, ?_⟩
  · dsimp [continuousMapPerturbedDist]
    have h1 := hexact_nonneg v ω
    rw [hexact] at h1
    exact add_nonneg h1 (continuousMapPerturbation_nonneg v ω)
  · refine isExtendedBMetric_iff.mpr ⟨fun _ _ ↦ by norm_num, hexact_nonneg, fun v ω ↦ ?_,
      fun v ω ↦ ?_, fun v ω z ↦ ?_⟩
    · rw [hexact]
      constructor
      · intro hsup
        ext t
        have hle : |v t - ω t| ^ 2 ≤ 0 := by
          rw [← hsup]
          exact le_ciSup (bddAbove_sq_sub v ω) t
        have hsq0 : |v t - ω t| ^ 2 = 0 := le_antisymm hle (by positivity)
        have habs0 : |v t - ω t| = 0 := (pow_eq_zero_iff (by norm_num)).mp hsq0
        exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
      · rintro rfl
        simp
    · rw [hexact, hexact]
      congr 1
      ext t
      rw [abs_sub_comm]
    · rw [hexact, hexact, hexact]
      by_cases hne : Nonempty (Set.Icc a b)
      · refine ciSup_le fun t ↦ ?_
        have h1 : |v t - ω t| ^ 2 ≤ ⨆ s : Set.Icc a b, |v s - ω s| ^ 2 :=
          le_ciSup (bddAbove_sq_sub v ω) t
        have h2 : |ω t - z t| ^ 2 ≤ ⨆ s : Set.Icc a b, |ω s - z s| ^ 2 :=
          le_ciSup (bddAbove_sq_sub ω z) t
        have htri : |v t - z t| ^ 2 ≤ 2 * (|v t - ω t| ^ 2 + |ω t - z t| ^ 2) := by
          have habs : |v t - z t| ≤ |v t - ω t| + |ω t - z t| := abs_sub_le _ _ _
          have hsq : |v t - z t| ^ 2 ≤ (|v t - ω t| + |ω t - z t|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hnonneg : 0 ≤ (|v t - ω t| - |ω t - z t|) ^ 2 := sq_nonneg _
          linarith
        linarith
      · rw [not_nonempty_iff] at hne
        simp

/-- Whenever $a \le b$, the perturbed distance `continuousMapPerturbedDist` on
$C([a, b], \mathbb{R})$ is not an extended $b$-metric for any control function $\zeta$, because
for the constant function $v \equiv 1$ we have $\mathcal{D}_\zeta(v, v) = 2 \neq 0$. -/
theorem not_isExtendedBMetric_continuousMap {a b : ℝ} (hab : a ≤ b)
    (ζ : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ) :
    ¬ IsExtendedBMetric ζ (@continuousMapPerturbedDist a b) := by
  intro hext
  let v₁ : C(Set.Icc a b, ℝ) := ContinuousMap.const _ 1
  have h0 : continuousMapPerturbedDist v₁ v₁ = 0 := hext.self v₁
  have hne : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have hval : continuousMapPerturbedDist v₁ v₁ = 2 := by
    dsimp [continuousMapPerturbedDist, continuousMapPerturbation, v₁]
    simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ciSup_const, abs_one, one_pow, one_add_one_eq_two, zero_add]
  linarith

end ContinuousMapExample

/-! ### Example 5: Perturbed $b$-Metric on $\ell^p(\mathbb{R})$ for $0 < p < 1$ -/

section LpPerturbedExample

/-- Perturbation mapping $\hbar(v, \omega) = \sum_{n=0}^{\infty} (|v_n|^p + |\omega_n|^p)$ on
$\ell^p(\mathbb{R})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpPerturbation {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) : ℝ :=
  ∑' n : ℕ, (|v n| ^ p + |ω n| ^ p)

/-- Definitional unfolding of `lpPerturbation`. -/
lemma lpPerturbation_def {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    lpPerturbation v ω = ∑' n : ℕ, (|v n| ^ p + |ω n| ^ p) := rfl

/-- Exact $b$-metric $d_s(v, \omega) = \left(\sum_{n=0}^{\infty} |v_n - \omega_n|^p\right)^{1/p}$
on $\ell^p(\mathbb{R})$ for $0 < p < 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpExactDist {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) : ℝ :=
  (∑' n : ℕ, |v n - ω n| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpExactDist`. -/
lemma lpExactDist_def {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    lpExactDist v ω = (∑' n : ℕ, |v n - ω n| ^ p) ^ (1 / p) := rfl

/-- Perturbed $b$-metric $\mathcal{D}_s(v, \omega) = d_s(v, \omega) + \hbar(v, \omega)$ on
$\ell^p(\mathbb{R})$ for $0 < p < 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpPerturbedDist {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) : ℝ :=
  lpExactDist v ω + lpPerturbation v ω

/-- Definitional unfolding of `lpPerturbedDist`. -/
lemma lpPerturbedDist_def {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    lpPerturbedDist v ω = lpExactDist v ω + lpPerturbation v ω := rfl

private lemma summable_lp_rpow {p : ℝ} (hp₀ : 0 < p)
    (v : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    Summable (fun n : ℕ ↦ |v n| ^ p) := by
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp₀.le]
    exact hp₀
  have h := (lp.memℓp v).summable hp_toReal
  rw [ENNReal.toReal_ofReal hp₀.le] at h
  simpa [Real.norm_eq_abs] using h

private lemma lpExactDist_nonneg {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    0 ≤ lpExactDist v ω := by
  dsimp [lpExactDist]
  exact Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _

private lemma lpPerturbation_nonneg {p : ℝ} (v ω : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    0 ≤ lpPerturbation v ω := by
  dsimp [lpPerturbation]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Convexity inequality $(A + B)^q \le 2^{q - 1} (A^q + B^q)$ for $A, B \ge 0$ and $q \ge 1$. -/
private lemma rpow_add_le_two_rpow_mul_add_rpow {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : 1 ≤ q) :
    (A + B) ^ q ≤ (2 : ℝ) ^ (q - 1) * (A ^ q + B ^ q) := by
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨A, hA⟩ ⟨B, hB⟩ hq

/-- On $\ell^p(\mathbb{R})$ with $0 < p < 1$, `lpPerturbedDist` is a perturbed $b$-metric with
constant $s = 2^{1/p}$ and perturbation `lpPerturbation`. -/
theorem isPerturbedBMetric_lp {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsPerturbedBMetric ((2 : ℝ) ^ (1 / p)) (@lpPerturbedDist p) (@lpPerturbation p) := by
  have hexact : exactDist (@lpPerturbedDist p) (@lpPerturbation p) = @lpExactDist p := by
    ext v ω
    simp [exactDist_apply, lpPerturbedDist]
  refine isPerturbedBMetric_iff.mpr ⟨fun v ω ↦ add_nonneg (lpExactDist_nonneg v ω)
    (lpPerturbation_nonneg v ω), lpPerturbation_nonneg, ?_⟩
  rw [hexact]
  refine BMetric.isBMetric_iff.mpr ⟨?_, lpExactDist_nonneg, fun v ω ↦ ?_, fun v ω ↦ ?_,
    fun v ω z ↦ ?_⟩
  · exact Real.one_le_rpow (by norm_num) (by positivity)
  · constructor
    · intro h
      dsimp [lpExactDist] at h
      have hsum0 : ∑' n : ℕ, |v n - ω n| ^ p = 0 :=
        (Real.rpow_eq_zero (tsum_nonneg fun _ ↦ by positivity) (one_div_ne_zero hp₀.ne')).mp h
      have hsum_sub : Summable (fun n : ℕ ↦ |v n - ω n| ^ p) := by
        simpa [lp.coeFn_sub] using summable_lp_rpow hp₀ (v - ω)
      ext n
      have hterm0 : |v n - ω n| ^ p = 0 := by
        have hle0 : |v n - ω n| ^ p ≤ ∑' k : ℕ, |v k - ω k| ^ p :=
          hsum_sub.le_tsum n (fun _ _ ↦ by positivity)
        linarith [show (0 : ℝ) ≤ |v n - ω n| ^ p by positivity]
      have habs0 : |v n - ω n| = 0 := (Real.rpow_eq_zero (abs_nonneg _) hp₀.ne').mp hterm0
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    · rintro rfl
      dsimp [lpExactDist]
      have h0 : ∑' n : ℕ, |v n - v n| ^ p = 0 := by
        simp [Real.zero_rpow hp₀.ne']
      rw [h0, Real.zero_rpow (one_div_ne_zero hp₀.ne')]
  · dsimp [lpExactDist]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [abs_sub_comm]
  · have hsum_vz : Summable (fun n : ℕ ↦ |v n - z n| ^ p) := by
      simpa [lp.coeFn_sub] using summable_lp_rpow hp₀ (v - z)
    have hsum_zω : Summable (fun n : ℕ ↦ |z n - ω n| ^ p) := by
      simpa [lp.coeFn_sub] using summable_lp_rpow hp₀ (z - ω)
    have hsum_vω : Summable (fun n : ℕ ↦ |v n - ω n| ^ p) := by
      simpa [lp.coeFn_sub] using summable_lp_rpow hp₀ (v - ω)
    have hsum_le : ∑' n : ℕ, |v n - ω n| ^ p ≤
        (∑' n : ℕ, |v n - z n| ^ p) + (∑' n : ℕ, |z n - ω n| ^ p) := by
      rw [← Summable.tsum_add hsum_vz hsum_zω]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_vω (hsum_vz.add hsum_zω)
      calc
        |v n - ω n| ^ p ≤ (|v n - z n| + |z n - ω n|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le _ _ _) hp₀.le
        _ ≤ |v n - z n| ^ p + |z n - ω n| ^ p :=
          Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp₀.le hp₁.le
    set A : ℝ := ∑' n : ℕ, |v n - z n| ^ p
    set B : ℝ := ∑' n : ℕ, |z n - ω n| ^ p
    have hA : 0 ≤ A := tsum_nonneg fun _ ↦ by positivity
    have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
    have hinv_ge1 : 1 ≤ 1 / p := one_le_one_div hp₀ hp₁.le
    have hpow1 : (∑' n : ℕ, |v n - ω n| ^ p) ^ (1 / p) ≤ (A + B) ^ (1 / p) :=
      Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsum_le (by positivity)
    have hpow2 : (A + B) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * (A ^ (1 / p) + B ^ (1 / p)) :=
      rpow_add_le_two_rpow_mul_add_rpow hA hB hinv_ge1
    have h2le : (2 : ℝ) ^ (1 / p - 1) ≤ (2 : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hAB_nonneg : 0 ≤ A ^ (1 / p) + B ^ (1 / p) :=
      add_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
    calc
      lpExactDist v ω = (∑' n : ℕ, |v n - ω n| ^ p) ^ (1 / p) := rfl
      _ ≤ (A + B) ^ (1 / p) := hpow1
      _ ≤ (2 : ℝ) ^ (1 / p - 1) * (A ^ (1 / p) + B ^ (1 / p)) := hpow2
      _ ≤ (2 : ℝ) ^ (1 / p) * (A ^ (1 / p) + B ^ (1 / p)) :=
          mul_le_mul_of_nonneg_right h2le hAB_nonneg
      _ = (2 : ℝ) ^ (1 / p) * (lpExactDist v z + lpExactDist z ω) := rfl

/-- On $\ell^p(\mathbb{R})$ with $0 < p < 1$, `lpPerturbedDist` is not a $b$-metric for any
constant $s \in \mathbb{R}$, because for the basis vector $e_0$ we have
$\mathcal{D}_s(e_0, e_0) = 2 \neq 0$. -/
theorem not_isBMetric_lp {p : ℝ} (hp₀ : 0 < p) (_hp₁ : p < 1) (s : ℝ) :
    ¬ BMetric.IsBMetric s (@lpPerturbedDist p) := by
  intro hbm
  let e₀ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := lp.single (ENNReal.ofReal p) 0 1
  have h0 : lpPerturbedDist e₀ e₀ = 0 := hbm.self e₀
  have hval : lpPerturbedDist e₀ e₀ = 2 := by
    have hsub : (∑' n : ℕ, |e₀ n - e₀ n| ^ p) = 0 := by
      simp [Real.zero_rpow hp₀.ne']
    have hsingle : ∀ n : ℕ, |e₀ n| ^ p + |e₀ n| ^ p = if n = 0 then 2 else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [e₀]
        norm_num
      · simp [e₀, hn, Real.zero_rpow hp₀.ne']
    dsimp [lpPerturbedDist, lpExactDist, lpPerturbation]
    rw [hsub, Real.zero_rpow (one_div_ne_zero hp₀.ne'), zero_add]
    simp_rw [hsingle]
    simp
  linarith

end LpPerturbedExample

end Papers.arxiv_2512_21341
