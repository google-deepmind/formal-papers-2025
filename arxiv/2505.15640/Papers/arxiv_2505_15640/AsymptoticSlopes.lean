module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15640.StringChainModel

import Papers.arxiv_2505_15640.HarmonicTrigBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymptotic Slopes for Total Average Energy and Total Average Displacement

Dominated-convergence limits for the discrete modal coefficients `a(n)/n`, `b₁(n)/n`, `b₂(n)/n`,
`b₃(n)/n`, `b(n)/n` (Section 3.3) and `a_K(n)/n³`, `b_{K1}(n)/n³`, `b_{K2}(n)/n³`, `b_{K3}(n)/n³`,
`b_K(n)/n³` (Section 3.4) of `arXiv:2505.15640v1` as the number of masses `n → ∞` at fixed
spectral cutoff `s` and non-nodal continuous damper position `p`
(`∀ k ∈ Finset.Icc 1 s, sin(π k p) ≠ 0`, satisfied in particular by all irrational `p` and unit
fractions `p = 1/q` with `q > s`).

## Main declarations

* Asymptotic energy slopes (Eqs. (48), (49), (54)): `energyLimitA`, `energyLimitB1`,
  `energyLimitB2`, `energyLimitB3`, `energyLimitB`, `energyLimitA_pos`, `energyLimitB_pos`,
  `tendsto_stringEnergyA_div_n`, `tendsto_stringEnergyB1_div_n`, `tendsto_stringEnergyB2_div_n`,
  `tendsto_stringEnergyB3_div_n`, `tendsto_stringEnergyB_div_n`.
* Asymptotic displacement slopes (Eqs. (63), (64), (66), (68)): `dispLimitATrue`,
  `dispLimitAPaper`, `dispLimitB1`, `dispLimitB2`, `dispLimitB3`, `dispLimitB`,
  `dispLimitAPaper_eq_two_mul_dispLimitATrue`, `dispLimitATrue_pos`, `dispLimitB_pos`,
  `tendsto_stringDispATrue_div_n_cube`, `tendsto_stringDispAPaper_div_n_cube`,
  `tendsto_stringDispB1_div_n_cube`, `tendsto_stringDispB2_div_n_cube`,
  `tendsto_stringDispB3_div_n_cube`, `tendsto_stringDispB_div_n_cube`.

## Source correspondence

* `OptDampPositMC2025.tex`:
  * Section 3.3 (Eqs. (48)–(55), lines 971–1112): `energyLimitA`, `energyLimitB1`, `energyLimitB2`,
    `energyLimitB3`, `energyLimitB`, `tendsto_stringEnergyA_div_n`,
    `tendsto_stringEnergyB1_div_n`, `tendsto_stringEnergyB2_div_n`,
    `tendsto_stringEnergyB3_div_n`, `tendsto_stringEnergyB_div_n`.
  * Section 3.4 (Eqs. (63)–(68), lines 1221–1286): `dispLimitATrue`, `dispLimitAPaper`,
    `dispLimitB1`, `dispLimitB2`, `dispLimitB3`, `dispLimitB`,
    `tendsto_stringDispATrue_div_n_cube`, `tendsto_stringDispAPaper_div_n_cube`,
    `tendsto_stringDispB1_div_n_cube`, `tendsto_stringDispB2_div_n_cube`,
    `tendsto_stringDispB3_div_n_cube`, `tendsto_stringDispB_div_n_cube`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15640

open Filter Topology

private lemma tendsto_finset_sum_real {ι : Type*} (I : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ I, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ I, f i n) atTop (nhds (∑ i ∈ I, a i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sin_sq_mode_arg (j : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)
      atTop (nhds (Real.sin (Real.pi * (j : ℝ) * p) ^ 2)) := by
  have harg : Tendsto (fun n : ℕ ↦ Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))
      atTop (nhds (Real.pi * (j : ℝ) * p)) := by
    have hlim := tendsto_nat_div_nat_add_one.const_mul (Real.pi * (j : ℝ) * p)
    rw [mul_one] at hlim
    refine hlim.congr fun n ↦ ?_; ring
  exact (Real.continuous_sin.tendsto _ |>.comp harg).pow 2

/-! ### 1. Asymptotic Slope Definitions -/

section SlopeDefinitions

/-- Asymptotic energy slope `α₁(s, p) = ∑_{k=1}^s 1 / sin²(π k p)` (Eq. (48)). -/
def energyLimitA (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2

theorem energyLimitA_def (s : ℕ) (p : ℝ) :
    energyLimitA s p = ∑ k ∈ Finset.Icc 1 s, 1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2 := by rfl

/-- Exact asymptotic first `b`-slope `β₁₁(s, p) = ∑_{k=1}^s sin²(π k p) / (π² k²)`
(limit of `b₁(n) / n`, correcting the factor-of-`2` typo in Eq. (49)). -/
def energyLimitB1 (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2)

theorem energyLimitB1_def (s : ℕ) (p : ℝ) :
    energyLimitB1 s p =
      ∑ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ^ 2 /
        (Real.pi ^ 2 * (k : ℝ) ^ 2) := by rfl

/-- Asymptotic second `b`-slope `β₁₂(s, p)` (limit of `b₂(n) / n`). -/
def energyLimitB2 (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
    if 1 ≤ j ∧ j ≠ k then
      (2 * (j : ℝ) ^ 2 * (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
        2 * (k : ℝ) ^ 2 * (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
        (Real.pi ^ 2 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
    else 0

theorem energyLimitB2_def (s : ℕ) (p : ℝ) :
    energyLimitB2 s p =
      ∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
        if 1 ≤ j ∧ j ≠ k then
          (2 * (j : ℝ) ^ 2 * (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
            2 * (k : ℝ) ^ 2 * (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
            (Real.pi ^ 2 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
        else 0 := by rfl

/-- Asymptotic third `b`-slope `β₁₃(s, p)` (limit of `b₃(n) / n`, `OptDampPositMC2025.tex:1071`). -/
def energyLimitB3 (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s,
    (1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2) *
      (∑' j : ℕ,
        if 1 ≤ j ∧ j ≠ k then
          2 * (k : ℝ) * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
            (Real.pi * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
        else 0) ^ 2

theorem energyLimitB3_def (s : ℕ) (p : ℝ) :
    energyLimitB3 s p =
      ∑ k ∈ Finset.Icc 1 s,
        (1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2) *
          (∑' j : ℕ,
            if 1 ≤ j ∧ j ≠ k then
              2 * (k : ℝ) * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                (Real.pi * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
            else 0) ^ 2 := by rfl

/-- Total asymptotic energy `b`-slope `β₁(s, p) = β₁₁(s, p) + β₁₂(s, p) + β₁₃(s, p)`. -/
def energyLimitB (s : ℕ) (p : ℝ) : ℝ :=
  energyLimitB1 s p + energyLimitB2 s p + energyLimitB3 s p

theorem energyLimitB_def (s : ℕ) (p : ℝ) :
    energyLimitB s p = energyLimitB1 s p + energyLimitB2 s p + energyLimitB3 s p := by rfl

/-- Exact asymptotic displacement `a`-slope
`γ₁^{true}(s, p) = ∑_{k=1}^s 1 / (2 k² π² sin²(π k p))`. -/
def dispLimitATrue (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)

theorem dispLimitATrue_def (s : ℕ) (p : ℝ) :
    dispLimitATrue s p =
      ∑ k ∈ Finset.Icc 1 s,
        1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2) := by rfl

/-- Printed asymptotic displacement `a`-slope `γ₁(s, p) = ∑_{k=1}^s 1 / (k² π² sin²(π k p))`
(Eq. (63)). -/
def dispLimitAPaper (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 1 / ((k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)

theorem dispLimitAPaper_def (s : ℕ) (p : ℝ) :
    dispLimitAPaper s p =
      ∑ k ∈ Finset.Icc 1 s,
        1 / ((k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2) := by rfl

theorem dispLimitAPaper_eq_two_mul_dispLimitATrue (s : ℕ) (p : ℝ) :
    dispLimitAPaper s p = 2 * dispLimitATrue s p := by
  rw [dispLimitAPaper, dispLimitATrue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set S := (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2
  by_cases hS : S = 0
  · have h2S0 : 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2 = 0 := by
      calc 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2 = 2 * S := by
            dsimp only [S]; ring
        _ = 0 := by rw [hS, mul_zero]
    rw [hS, h2S0, div_zero, mul_zero]
  · have h2S : 2 * S = 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2 := by
      dsimp only [S]; ring
    rw [← h2S]; field_simp

/-- Asymptotic first displacement `b`-slope `γ₂₁(s, p) = ∑_{k=1}^s sin²(π k p) / (π⁴ k⁴)`. -/
def dispLimitB1 (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 4 * (k : ℝ) ^ 4)

theorem dispLimitB1_def (s : ℕ) (p : ℝ) :
    dispLimitB1 s p =
      ∑ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ^ 2 /
        (Real.pi ^ 4 * (k : ℝ) ^ 4) := by rfl

/-- Asymptotic second displacement `b`-slope `γ₂₂(s, p)`. -/
def dispLimitB2 (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
    if 1 ≤ j ∧ j ≠ k then
      2 * (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
        (Real.pi ^ 4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
    else 0

theorem dispLimitB2_def (s : ℕ) (p : ℝ) :
    dispLimitB2 s p =
      ∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
        if 1 ≤ j ∧ j ≠ k then
          2 * (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
            (Real.pi ^ 4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
        else 0 := by rfl

/-- Asymptotic third displacement `b`-slope `γ₂₃(s, p)`. -/
def dispLimitB3 (s : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s,
    (1 / (2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) *
      (∑' j : ℕ,
        if 1 ≤ j ∧ j ≠ k then
          2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
            (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
        else 0) ^ 2

theorem dispLimitB3_def (s : ℕ) (p : ℝ) :
    dispLimitB3 s p =
      ∑ k ∈ Finset.Icc 1 s,
        (1 / (2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) *
          (∑' j : ℕ,
            if 1 ≤ j ∧ j ≠ k then
              2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
            else 0) ^ 2 := by rfl

/-- Total asymptotic displacement `b`-slope `γ₂(s, p) = γ₂₁(s, p) + γ₂₂(s, p) + γ₂₃(s, p)`. -/
def dispLimitB (s : ℕ) (p : ℝ) : ℝ :=
  dispLimitB1 s p + dispLimitB2 s p + dispLimitB3 s p

theorem dispLimitB_def (s : ℕ) (p : ℝ) :
    dispLimitB s p = dispLimitB1 s p + dispLimitB2 s p + dispLimitB3 s p := by rfl

end SlopeDefinitions

/-! ### 2. Strict Positivity of Asymptotic Slopes -/

section SlopePositivity

/-- Positivity of `energyLimitA s p` for `1 ≤ s` and `sin(π p) ≠ 0`. -/
theorem energyLimitA_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : Real.sin (Real.pi * p) ≠ 0) :
    0 < energyLimitA s p := by
  rw [energyLimitA]
  refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩, ?_⟩
  have hne : Real.sin (Real.pi * ((1 : ℕ) : ℝ) * p) ≠ 0 := by simpa using hp
  exact one_div_pos.mpr (sq_pos_of_ne_zero hne)

private lemma energyLimitB2_nonneg (s : ℕ) (p : ℝ) : 0 ≤ energyLimitB2 s p := by
  rw [energyLimitB2]
  exact Finset.sum_nonneg fun k _ ↦ tsum_nonneg fun j ↦ by split_ifs <;> positivity

private lemma energyLimitB3_nonneg (s : ℕ) (p : ℝ) : 0 ≤ energyLimitB3 s p := by
  rw [energyLimitB3]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- Positivity of `energyLimitB s p` for `1 ≤ s` and `sin(π p) ≠ 0`. -/
theorem energyLimitB_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : Real.sin (Real.pi * p) ≠ 0) :
    0 < energyLimitB s p := by
  rw [energyLimitB, energyLimitB1]
  have hb1 : 0 < ∑ k ∈ Finset.Icc 1 s,
      Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩, ?_⟩
    have hne : Real.sin (Real.pi * ((1 : ℕ) : ℝ) * p) ≠ 0 := by simpa using hp
    exact div_pos (sq_pos_of_ne_zero hne) (by positivity)
  linarith [energyLimitB2_nonneg s p, energyLimitB3_nonneg s p]

/-- Positivity of `dispLimitATrue s p` for `1 ≤ s` and `sin(π p) ≠ 0`. -/
theorem dispLimitATrue_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : Real.sin (Real.pi * p) ≠ 0) :
    0 < dispLimitATrue s p := by
  rw [dispLimitATrue]
  refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩, ?_⟩
  have hne : Real.sin (Real.pi * ((1 : ℕ) : ℝ) * p) ≠ 0 := by simpa using hp
  exact one_div_pos.mpr (mul_pos (by positivity) (sq_pos_of_ne_zero hne))

/-- Positivity of `dispLimitB s p` for `1 ≤ s` and `sin(π p) ≠ 0`. -/
theorem dispLimitB_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : Real.sin (Real.pi * p) ≠ 0) :
    0 < dispLimitB s p := by
  rw [dispLimitB, dispLimitB1, dispLimitB2, dispLimitB3]
  have hb1 : 0 < ∑ k ∈ Finset.Icc 1 s,
      Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 4 * (k : ℝ) ^ 4) := by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩, ?_⟩
    have hne : Real.sin (Real.pi * ((1 : ℕ) : ℝ) * p) ≠ 0 := by simpa using hp
    exact div_pos (sq_pos_of_ne_zero hne) (by positivity)
  have hb2 : 0 ≤ ∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
      if 1 ≤ j ∧ j ≠ k then
        2 * (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
          (Real.pi ^ 4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
      else 0 :=
    Finset.sum_nonneg fun k _ ↦ tsum_nonneg fun j ↦ by split_ifs <;> positivity
  have hb3 : 0 ≤ ∑ k ∈ Finset.Icc 1 s,
      (1 / (2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) *
        (∑' j : ℕ,
          if 1 ≤ j ∧ j ≠ k then
            2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
              (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
          else 0) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  linarith

end SlopePositivity

/-! ### 3. Energy Slope Limits (`Section 3.3`) -/

section EnergyLimits

/-- Eq. (48): `lim_{n → ∞} a(n) / n = α₁(s, p)` for any `p` with
`sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringEnergyA_div_n (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringEnergyA s n p / (n : ℝ)) atTop (nhds (energyLimitA s p)) := by
  rw [energyLimitA]
  have hsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          (((n : ℝ) + 1) / (n : ℝ)) /
            Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)
        atTop (nhds (∑ k ∈ Finset.Icc 1 s, 1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    exact tendsto_nat_add_one_div_nat.div (tendsto_sin_sq_mode_arg k p) (pow_ne_zero 2 (hp k hk))
  refine hsum.congr fun n ↦ ?_
  rw [stringEnergyA_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Eq. (49): `lim_{n → ∞} b₁(n) / n = β₁₁(s, p)`. -/
theorem tendsto_stringEnergyB1_div_n (s : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ stringEnergyB1 s n p / (n : ℝ)) atTop (nhds (energyLimitB1 s p)) := by
  rw [energyLimitB1]
  have hsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          (((n : ℝ) + 1) / (n : ℝ)) *
            Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
            (4 * (((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))) ^ 2))
        atTop (nhds (∑ k ∈ Finset.Icc 1 s,
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2))) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden :
        Tendsto (fun n : ℕ ↦
            4 * (((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))) ^ 2)
          atTop (nhds (4 * ((Real.pi * (k : ℝ) / 2) ^ 2))) :=
      ((tendsto_nat_add_one_mul_sin_div (Real.pi * (k : ℝ))).pow 2).const_mul 4
    have hlim := (tendsto_nat_add_one_div_nat.mul
      (tendsto_sin_sq_mode_arg k p)).div hden (by have := Real.pi_ne_zero; positivity)
    have hval :
        1 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (4 * (Real.pi * (k : ℝ) / 2) ^ 2) =
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      have := Real.pi_ne_zero; field_simp; ring
    rwa [hval] at hlim
  refine hsum.congr fun n ↦ ?_
  rw [stringEnergyB1_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp

private lemma summable_energyB2_bound (k : ℕ) :
    Summable (fun j : ℕ ↦
      if 1 ≤ j ∧ j ≠ k then
        (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
          ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
      else 0) := by
  let bound : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≠ k then
      (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
        ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
    else 0
  change Summable bound
  have hp2 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j - k : ℕ) : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff (k + 1)]
    refine (hp2.comp_injective (add_left_injective 1)).congr fun m ↦ ?_
    have hnat : m + (k + 1) - k = 1 + m := by omega
    simp only [Function.comp_apply, hnat, Nat.add_comm m 1]
  have hdom : Summable (fun j : ℕ ↦ (3 * Real.pi ^ 2 + 192) *
      (1 / ((j - k : ℕ) : ℝ) ^ 2)) := hshift.mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ by dsimp only [bound]; split_ifs <;> positivity)
    (fun j ↦ ?_)
    (hdom.add (summable_of_ne_finset_zero
      (f := fun j ↦ if j ∈ Finset.range (2 * k + 1) then bound j else 0)
      (s := Finset.range (2 * k + 1)) fun j hj ↦ ite_eq_right hj))
  dsimp only [bound]
  by_cases hjk : 1 ≤ j ∧ j ≠ k
  · rw [ite_eq_left hjk]
    by_cases hle2k : j ≤ 2 * k
    · have hmem : j ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
      rw [ite_eq_left hmem]
      linarith [show (0 : ℝ) ≤ (3 * Real.pi ^ 2 + 192) *
        (1 / ((j - k : ℕ) : ℝ) ^ 2) by positivity]
    · have hmem : j ∉ Finset.range (2 * k + 1) := by simp; omega
      rw [ite_eq_right hmem, add_zero]
      have hj_gt : 2 * k + 1 ≤ j := by omega
      have hpos_sub : (0 : ℝ) < ((j - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_le_2sub : (j : ℝ) ≤ 2 * ((j - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (k : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
          have : 2 * (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ j)
          linarith
        linarith
      have hk_le_sub : (k : ℝ) ≤ ((j - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : 2 * (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ j)
        linarith
      have hnum_le : Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2 ≤
          (3 * Real.pi ^ 2 + 192) * ((j - k : ℕ) : ℝ) ^ 2 := by
        have hj2 : (j : ℝ) ^ 2 ≤ 4 * ((j - k : ℕ) : ℝ) ^ 2 := by nlinarith
        have hk2 : (k : ℝ) ^ 2 ≤ ((j - k : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg Real.pi]
      have hden_ge : ((j - k : ℕ) : ℝ) ^ 4 ≤ ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
        have hfac : ((j - k : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
          rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j - k : ℕ) : ℝ) * ((j : ℝ) + (k : ℝ)) by
            rw [Nat.cast_sub (by omega)]; ring, sq]
          have hsub_le_add : ((j - k : ℕ) : ℝ) ≤ (j : ℝ) + (k : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
          exact mul_le_mul_of_nonneg_left hsub_le_add hpos_sub.le
        nlinarith [sq_nonneg ((j - k : ℕ) : ℝ)]
      calc (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
            ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
          ≤ ((3 * Real.pi ^ 2 + 192) * ((j - k : ℕ) : ℝ) ^ 2) /
              ((j - k : ℕ) : ℝ) ^ 4 :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (3 * Real.pi ^ 2 + 192) * (1 / ((j - k : ℕ) : ℝ) ^ 2) := by
            have : ((j - k : ℕ) : ℝ) ≠ 0 := hpos_sub.ne'
            field_simp
  · rw [ite_eq_right hjk]
    exact add_nonneg (by positivity) (by split_ifs <;> positivity)

private lemma eventually_mem_Icc_erase_of_ge {j k : ℕ} (hjk : 1 ≤ j ∧ j ≠ k) :
    ∀ᶠ n : ℕ in atTop, j ∈ (Finset.Icc 1 n).erase k := by
  filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  exact Finset.mem_erase.mpr ⟨hjk.2, Finset.mem_Icc.mpr ⟨hjk.1, le_trans (le_max_left j 1) hn⟩⟩

private lemma energyB2_mode_dom_eventually {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      ‖if j ∈ (Finset.Icc 1 n).erase k then stringEnergyGamma j k n p / (n : ℝ) else 0‖ ≤
        if 1 ≤ j ∧ j ≠ k then
          (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
            ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
        else 0 := by
  filter_upwards [eventually_ge_atTop (4 * s)] with n hn4s j
  split_ifs with hmem hjk
  · have hj_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hmem).2
    have hjk_ne : j ≠ k := (Finset.mem_erase.mp hmem).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hgamma_nn : 0 ≤ stringEnergyGamma j k n p := by
      rw [stringEnergyGamma_def]; positivity
    rw [Real.norm_of_nonneg (div_nonneg hgamma_nn hn_pos.le)]
    have hnum_le :
        2 * Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
            (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) +
          2 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
            (3 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) ≤
        Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 := by
      have hsj : Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 ≤
          (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 := by
        have := Real.sin_le (by positivity : 0 ≤ Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2))
        have hle_pi : Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2) ≤ Real.pi := by
          rw [div_le_iff₀ (by positivity)]
          have hj_le_n : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_mem.2
          nlinarith [Real.pi_pos]
        nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi]
      have hsk : Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 ≤
          (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 := by
        have := Real.sin_le (by positivity : 0 ≤ Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2))
        have hle_pi : Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2) ≤ Real.pi := by
          rw [div_le_iff₀ (by positivity)]
          have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans hks (by omega))
          nlinarith [Real.pi_pos]
        nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi]
      have hb1 := Real.sin_sq_le_one (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))
      have hb2 := Real.sin_sq_le_one (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))
      have hnn1 : 0 ≤ Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 := sq_nonneg _
      calc 2 * Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
              (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) +
            2 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
              (3 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)
          ≤ 2 * (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 * (1 + 1) +
              2 * (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 * (3 * 1 + 1) := by nlinarith
        _ = Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 := by
            field_simp; ring
    by_cases hadd : j + k ≤ n + 1
    · have hcos := abs_cos_sub_cos_ge_of_add_le hj_mem.1 hk1 hjk_ne hadd
      have hdiff_ne : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
        have : (j : ℝ) ≠ (k : ℝ) := by exact_mod_cast hjk_ne
        rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) * ((j : ℝ) + (k : ℝ)) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr this) (by positivity)
      have hcos_sq :
          4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 / ((n : ℝ) + 1) ^ 4 ≤
            (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
              Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hcos 2
        rw [sq_abs] at hsq
        convert hsq using 1
        rw [div_pow, mul_pow, sq_abs]; ring
      have hn_ratio : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]
        linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      calc stringEnergyGamma j k n p / (n : ℝ)
          ≤ (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2) /
              (((n : ℝ) + 1) * (4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 / ((n : ℝ) + 1) ^ 4) *
                (n : ℝ)) := by
            rw [stringEnergyGamma_def, div_div]
            exact div_le_div₀ (by positivity) hnum_le (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcos_sq hn1_pos.le) hn_pos.le)
        _ = (((n : ℝ) + 1) / (n : ℝ)) *
              (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) /
                (4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)) := by
            field_simp
        _ ≤ 2 * (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) /
              (4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)) :=
            mul_le_mul_of_nonneg_right hn_ratio (by positivity)
        _ = (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2) /
              ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by field_simp; ring
        _ ≤ (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
              ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg (j : ℝ)]) (sq_nonneg _)
    · push Not at hadd
      have hcos := abs_cos_sub_cos_ge_of_add_gt hk1 hks hj_mem.2 hadd (by omega)
      have hcos_sq : (1 : ℝ) / 4 ≤
          (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hcos 2
        rw [sq_abs] at hsq; linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
      have hnum12 :
          2 * Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
              (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) +
            2 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
              (3 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) ≤ 12 := by
        have h1 := Real.sin_sq_le_one (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2))
        have h2 := Real.sin_sq_le_one (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2))
        have h3 := Real.sin_sq_le_one (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))
        have h4 := Real.sin_sq_le_one (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))
        nlinarith [sq_nonneg (Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2))),
          sq_nonneg (Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2))),
          sq_nonneg (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))),
          sq_nonneg (Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)))]
      have hj_gt : k < j := by omega
      have hsq_diff_le : ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 ≤ (j : ℝ) ^ 4 := by
        have h0 : 0 ≤ (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
          have : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_gt.le
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        have hle_j2 : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (k : ℝ)]
        calc ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
            ≤ ((j : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 hle_j2 2
          _ = (j : ℝ) ^ 4 := by ring
      have hj_le_n : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_mem.2
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_mem.1
      calc stringEnergyGamma j k n p / (n : ℝ)
          ≤ 12 / (((n : ℝ) + 1) * (1 / 4) * (n : ℝ)) := by
            rw [stringEnergyGamma_def, div_div]
            exact div_le_div₀ (by positivity) hnum12 (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcos_sq hn1_pos.le) hn_pos.le)
        _ ≤ 48 / (n : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ (48 * (j : ℝ) ^ 2) / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by
              have : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hj_gt
              have : (0 : ℝ) < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
              positivity)]
            have hj4_le : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
              have hj2_n2 : (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
              calc (j : ℝ) ^ 4 = (j : ℝ) ^ 2 * (j : ℝ) ^ 2 := by ring
                _ ≤ (j : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hj2_n2 (sq_nonneg _)
            linarith [hsq_diff_le, hj4_le]
        _ ≤ (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
              ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤
              Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 by positivity])
              (sq_nonneg _)
  · exfalso; simp only [Finset.mem_erase, Finset.mem_Icc] at hmem; omega
  · rw [norm_zero]; positivity
  · simp

private lemma tendsto_energyB2_mode_div_n {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) (p : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (∑ j ∈ (Finset.Icc 1 n).erase k, stringEnergyGamma j k n p) / (n : ℝ))
      atTop
      (nhds (∑' j : ℕ,
        if 1 ≤ j ∧ j ≠ k then
          (2 * (j : ℝ) ^ 2 * (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
            2 * (k : ℝ) ^ 2 * (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
            (Real.pi ^ 2 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
        else 0)) := by
  let f : ℕ → ℕ → ℝ := fun n j ↦
    if j ∈ (Finset.Icc 1 n).erase k then stringEnergyGamma j k n p / (n : ℝ) else 0
  let fLim : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≠ k then
      (2 * (j : ℝ) ^ 2 * (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
        2 * (k : ℝ) ^ 2 * (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
        (Real.pi ^ 2 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
    else 0
  let bound : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≠ k then
      (Real.pi ^ 2 * ((j : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2) / 2 + 48 * (j : ℝ) ^ 2) /
        ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
    else 0
  have hpoint : ∀ j : ℕ, Tendsto (fun n ↦ f n j) atTop (nhds (fLim j)) := by
    intro j
    dsimp only [f, fLim]
    by_cases hjk : 1 ≤ j ∧ j ≠ k
    · rw [ite_eq_left hjk]
      have hjk_ne : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
        have : (j : ℝ) ≠ (k : ℝ) := by exact_mod_cast hjk.2
        have : (j : ℝ) + (k : ℝ) ≠ 0 := by positivity
        rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) * ((j : ℝ) + (k : ℝ)) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr ‹(j : ℝ) ≠ (k : ℝ)›) ‹_›
      have hkj_ne : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := fun h ↦ hjk_ne (by linear_combination -h)
      have hnum1 :
          Tendsto (fun n : ℕ ↦
              2 * (((n : ℝ) + 1) * Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2))) ^ 2 *
                (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                  Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2))
            atTop (nhds (2 * (Real.pi * (j : ℝ) / 2) ^ 2 *
              (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2))) := by
        have hsj := tendsto_nat_add_one_mul_sin_div (Real.pi * (j : ℝ))
        have hsj' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
            Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)))
            atTop (nhds (Real.pi * (j : ℝ) / 2)) :=
          hsj.congr fun n ↦ by ring_nf
        exact ((hsj'.pow 2).const_mul 2).mul
          ((tendsto_sin_sq_mode_arg j p).add (tendsto_sin_sq_mode_arg k p))
      have hnum2 :
          Tendsto (fun n : ℕ ↦
              2 * (((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2))) ^ 2 *
                (3 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                  Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2))
            atTop (nhds (2 * (Real.pi * (k : ℝ) / 2) ^ 2 *
              (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * p) ^ 2))) := by
        have hsk := tendsto_nat_add_one_mul_sin_div (Real.pi * (k : ℝ))
        have hsk' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
            Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)))
            atTop (nhds (Real.pi * (k : ℝ) / 2)) :=
          hsk.congr fun n ↦ by ring_nf
        exact ((hsk'.pow 2).const_mul 2).mul
          (((tendsto_sin_sq_mode_arg j p).const_mul 3).add (tendsto_sin_sq_mode_arg k p))
      have hden :
          Tendsto (fun n : ℕ ↦
              ((n : ℝ) / ((n : ℝ) + 1)) *
                (((n : ℝ) + 1) ^ 2 *
                  (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                    Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)))) ^ 2)
            atTop (nhds (1 * (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2) ^ 2)) :=
        tendsto_nat_div_nat_add_one.mul ((tendsto_nat_add_one_sq_mul_cos_sub_cos j k).pow 2)
      have hdiv := (hnum1.add hnum2).div hden
        (by have := Real.pi_ne_zero; positivity)
      have hval :
          (2 * (Real.pi * (j : ℝ) / 2) ^ 2 *
              (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
            2 * (Real.pi * (k : ℝ) / 2) ^ 2 *
              (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
            (1 * (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2) ^ 2) =
          (2 * (j : ℝ) ^ 2 * (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
            2 * (k : ℝ) ^ 2 * (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
            (Real.pi ^ 2 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2) := by
        have := Real.pi_ne_zero
        rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = -((j : ℝ) ^ 2 - (k : ℝ) ^ 2) by ring]
        field_simp
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_mem_Icc_erase_of_ge hjk, eventually_ge_atTop 1] with n hmem hn1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Pi.div_apply]
      rw [ite_eq_left hmem, stringEnergyGamma_def,
        show 2 * (n : ℝ) + 2 = 2 * ((n : ℝ) + 1) by ring]
      field_simp
    · rw [ite_eq_right hjk]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hnot : j ∉ (Finset.Icc 1 n).erase k := by
        simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [ite_eq_right hnot]
  have htsum := tendsto_tsum_of_dominated_convergence
    (summable_energyB2_bound k) hpoint (energyB2_mode_dom_eventually hk1 hks p)
  refine htsum.congr fun n ↦ ?_
  rw [tsum_eq_sum (s := (Finset.Icc 1 n).erase k)
    (fun j hj ↦ by dsimp only [f]; rw [ite_eq_right hj]), Finset.sum_div]
  exact Finset.sum_congr rfl fun j hj ↦ by dsimp only [f]; rw [ite_eq_left hj]

/-- Dominated convergence limit for `b₂(n) / n`: `lim_{n → ∞} b₂(n) / n = β₁₂(s, p)`. -/
theorem tendsto_stringEnergyB2_div_n (s : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ stringEnergyB2 s n p / (n : ℝ)) atTop (nhds (energyLimitB2 s p)) := by
  rw [energyLimitB2]
  have hsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          (∑ j ∈ (Finset.Icc 1 n).erase k, stringEnergyGamma j k n p) / (n : ℝ))
        atTop (nhds (∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
          if 1 ≤ j ∧ j ≠ k then
            (2 * (j : ℝ) ^ 2 * (Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * p) ^ 2) +
              2 * (k : ℝ) ^ 2 * (3 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 +
                Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) /
              (Real.pi ^ 2 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
          else 0)) :=
    tendsto_finset_sum_real _ fun k hk ↦
      tendsto_energyB2_mode_div_n (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 p
  refine hsum.congr fun n ↦ ?_
  rw [stringEnergyB2_def, Finset.sum_div]

private lemma tendsto_inner_cot_sum {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) (p : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∑ j ∈ (Finset.Icc 1 n).erase k,
        Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
          (((n : ℝ) + 1) ^ 2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)))))
      atTop
      (nhds (∑' j : ℕ,
        if 1 ≤ j ∧ j ≠ k then
          2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
            (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
        else 0)) := by
  let f : ℕ → ℕ → ℝ := fun n j ↦
    if j ∈ (Finset.Icc 1 n).erase k then
      Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
        (((n : ℝ) + 1) ^ 2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))
    else 0
  let fLim : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≠ k then
      2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
        (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
    else 0
  let bound : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≠ k then 4 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| else 0
  have hpoint : ∀ j : ℕ, Tendsto (fun n ↦ f n j) atTop (nhds (fLim j)) := by
    intro j
    dsimp only [f, fLim]
    by_cases hjk : 1 ≤ j ∧ j ≠ k
    · rw [ite_eq_left hjk]
      have hjk_ne : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by
        have : (k : ℝ) ≠ (j : ℝ) := by exact_mod_cast hjk.2.symm
        rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ)) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr this) (by positivity)
      have hdiv := (tendsto_sin_sq_mode_arg j p).div
        (tendsto_nat_add_one_sq_mul_cos_sub_cos j k)
        (by have := Real.pi_ne_zero; positivity)
      have hval :
          Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
              (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2) =
            2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
              (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2)) := by
        have := Real.pi_ne_zero; field_simp
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (max j 1)] with n hn
      have hmem : j ∈ (Finset.Icc 1 n).erase k := Finset.mem_erase.mpr
        ⟨hjk.2, Finset.mem_Icc.mpr ⟨hjk.1, le_trans (le_max_left j 1) hn⟩⟩
      dsimp only [Pi.div_apply]
      rw [ite_eq_left hmem]
    · rw [ite_eq_right hjk]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hnot : j ∉ (Finset.Icc 1 n).erase k := by
        simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [ite_eq_right hnot]
  have hbound_summable : Summable bound := (summable_one_div_sq_sub_sq k).mul_left 4 |>.congr
    fun j ↦ by dsimp only [bound]; split_ifs <;> ring
  have hdom_ev : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ‖f n j‖ ≤ bound j := by
    filter_upwards [eventually_ge_atTop (4 * s)] with n hn4s j
    dsimp only [f, bound]
    split_ifs with hmem hjk
    · have hj_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hmem).2
      have hjk_ne : j ≠ k := (Finset.mem_erase.mp hmem).1
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiff_ne : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
        have : (j : ℝ) ≠ (k : ℝ) := by exact_mod_cast hjk_ne
        rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) * ((j : ℝ) + (k : ℝ)) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr this) (by positivity)
      rw [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg _),
        abs_mul, abs_of_pos (sq_pos_of_pos hn1_pos)]
      by_cases hadd : j + k ≤ n + 1
      · have hcos := abs_cos_sub_cos_ge_of_add_le hj_mem.1 hk1 hjk_ne hadd
        calc Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
                (((n : ℝ) + 1) ^ 2 *
                  |Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                    Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))|)
              ≤ 1 / (((n : ℝ) + 1) ^ 2 *
                  (2 * |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| / ((n : ℝ) + 1) ^ 2)) :=
                div_le_div₀ zero_le_one (Real.sin_sq_le_one _)
                  (by positivity)
                  (mul_le_mul_of_nonneg_left hcos (sq_nonneg _))
            _ = (1 / 2) / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| := by field_simp
            _ ≤ 4 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| :=
                div_le_div_of_nonneg_right (by norm_num) (abs_nonneg _)
      · push Not at hadd
        have hcos := abs_cos_sub_cos_ge_of_add_gt hk1 hks hj_mem.2 hadd (by omega)
        have hjk_le : |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
          have hj_gt : k < j := by omega
          have hpos : 0 < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
            have : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hj_gt
            nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
          rw [abs_of_pos hpos]
          have hj_le : (j : ℝ) ≤ (n : ℝ) + 1 := by
            have : j ≤ n + 1 := by omega
            exact_mod_cast this
          nlinarith [sq_nonneg (k : ℝ), show (0 : ℝ) ≤ (j : ℝ) by positivity]
        calc Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
                (((n : ℝ) + 1) ^ 2 *
                  |Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                    Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))|)
              ≤ 1 / (((n : ℝ) + 1) ^ 2 * ((1 : ℝ) / 2)) :=
                div_le_div₀ zero_le_one (Real.sin_sq_le_one _)
                  (by positivity)
                  (mul_le_mul_of_nonneg_left hcos (sq_nonneg _))
            _ = 2 / ((n : ℝ) + 1) ^ 2 := by field_simp
            _ ≤ 4 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
                rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr hdiff_ne)]
                nlinarith
    · exfalso; simp only [Finset.mem_erase, Finset.mem_Icc] at hmem; omega
    · rw [norm_zero]; positivity
    · simp
  have htsum := tendsto_tsum_of_dominated_convergence hbound_summable hpoint hdom_ev
  refine htsum.congr fun n ↦ ?_
  rw [tsum_eq_sum (s := (Finset.Icc 1 n).erase k)
    (fun j hj ↦ by dsimp only [f]; rw [ite_eq_right hj])]
  refine Finset.sum_congr rfl fun j hj ↦ by
    dsimp only [f]; rw [ite_eq_left hj]

/-- Eq. (52): `lim_{n → ∞} b₃(n) / n = β₁₃(s, p)` for any `p` with
`sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringEnergyB3_div_n (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringEnergyB3 s n p / (n : ℝ)) atTop (nhds (energyLimitB3 s p)) := by
  rw [energyLimitB3]
  have hsum :
      Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          (4 * (((n : ℝ) + 1) / (n : ℝ)) *
              (((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2))) ^ 2 /
            Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) *
            (∑ j ∈ (Finset.Icc 1 n).erase k,
              Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
                (((n : ℝ) + 1) ^ 2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                  Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2)
        atTop
        (nhds (∑ k ∈ Finset.Icc 1 s,
          (1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2) *
            (∑' j : ℕ,
              if 1 ≤ j ∧ j ≠ k then
                2 * (k : ℝ) * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                  (Real.pi * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
              else 0) ^ 2)) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
    have hne := hp k hk
    have hsk' : Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)))
        atTop (nhds (Real.pi * (k : ℝ) / 2)) :=
      (tendsto_nat_add_one_mul_sin_div (Real.pi * (k : ℝ))).congr fun n ↦ by ring_nf
    have hpref :
        Tendsto
          (fun n : ℕ ↦ 4 * (((n : ℝ) + 1) / (n : ℝ)) *
              (((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2))) ^ 2 /
            Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)
          atTop
          (nhds (4 * 1 * (Real.pi * (k : ℝ) / 2) ^ 2 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) :=
      ((tendsto_nat_add_one_div_nat.const_mul 4).mul (hsk'.pow 2)).div
        (tendsto_sin_sq_mode_arg k p) (pow_ne_zero 2 hne)
    have hlim := hpref.mul ((tendsto_inner_cot_sum hk1 hks p).pow 2)
    have hpull :
        (∑' j : ℕ,
          if 1 ≤ j ∧ j ≠ k then
            2 * (k : ℝ) * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
              (Real.pi * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
          else 0) =
        (Real.pi * (k : ℝ)) *
          (∑' j : ℕ,
            if 1 ≤ j ∧ j ≠ k then
              2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
            else 0) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      split_ifs with hjk
      · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      · simp
    rw [hpull]
    have hval :
        (4 * 1 * (Real.pi * (k : ℝ) / 2) ^ 2 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2) *
          (∑' j : ℕ,
            if 1 ≤ j ∧ j ≠ k then
              2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
            else 0) ^ 2 =
        (1 / Real.sin (Real.pi * (k : ℝ) * p) ^ 2) *
          ((Real.pi * (k : ℝ)) *
            (∑' j : ℕ,
              if 1 ≤ j ∧ j ≠ k then
                2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                  (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
              else 0)) ^ 2 := by ring
    rwa [hval] at hlim
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [stringEnergyB3_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set S := ∑ j ∈ (Finset.Icc 1 n).erase k,
    Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
      (((n : ℝ) + 1) ^ 2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))
  have hS :
      (∑ j ∈ (Finset.Icc 1 n).erase k,
        Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
          (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) =
      ((n : ℝ) + 1) * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [hS]; field_simp

/-- Total asymptotic energy `b`-slope limit (Eq. (54)):
`lim_{n → ∞} b(n) / n = β₁(s, p)` for any `p` with `sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringEnergyB_div_n (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringEnergyB s n p / (n : ℝ)) atTop (nhds (energyLimitB s p)) := by
  rw [energyLimitB]
  have hlim := ((tendsto_stringEnergyB1_div_n s p).add (tendsto_stringEnergyB2_div_n s p)).add
    (tendsto_stringEnergyB3_div_n s hp)
  refine hlim.congr fun n ↦ ?_
  rw [stringEnergyB_def]; ring

end EnergyLimits

/-! ### 4. Displacement Slope Limits (`Section 3.4`) -/

section DisplacementLimits

/-- Exact asymptotic displacement `a`-slope limit:
`lim_{n → ∞} a_K^{true}(n) / n³ = γ₁^{true}(s, p)` for any `p` with
`sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringDispATrue_div_n_cube (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringDispATrue s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispLimitATrue s p)) := by
  rw [dispLimitATrue]
  have hsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          (((n : ℝ) + 1) / (n : ℝ)) /
            (8 * ((n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))) ^ 2 *
              Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2))
        atTop (nhds (∑ k ∈ Finset.Icc 1 s,
          1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2))) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne := hp k hk
    have hden :
        Tendsto (fun n : ℕ ↦
            8 * ((n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))) ^ 2 *
              Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)
          atTop (nhds (8 * (Real.pi * (k : ℝ) / 2) ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) :=
      (((tendsto_nat_mul_sin_div (Real.pi * (k : ℝ))).pow 2).const_mul 8).mul
        (tendsto_sin_sq_mode_arg k p)
    have hlim := tendsto_nat_add_one_div_nat.div hden
      (by have := Real.pi_ne_zero; exact mul_ne_zero (by positivity) (pow_ne_zero 2 hne))
    have hval :
        1 / (8 * (Real.pi * (k : ℝ) / 2) ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2) =
          1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2) := by
      ring
    rwa [hval] at hlim
  refine hsum.congr fun n ↦ ?_
  rw [stringDispATrue_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Printed asymptotic displacement `a`-slope limit (Eq. (63)):
`lim_{n → ∞} a_K(n) / n³ = γ₁(s, p)` for any `p` with `sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringDispAPaper_div_n_cube (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringDispAPaper s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispLimitAPaper s p)) := by
  rw [dispLimitAPaper_eq_two_mul_dispLimitATrue]
  have hlim := (tendsto_stringDispATrue_div_n_cube s hp).const_mul 2
  refine hlim.congr fun n ↦ ?_
  rw [stringDispAPaper_eq_two_mul_stringDispATrue]; ring

/-- Asymptotic first displacement `b`-slope limit (Eq. (64)):
`lim_{n → ∞} b_{K1}(n) / n³ = γ₂₁(s, p)`. -/
theorem tendsto_stringDispB1_div_n_cube (s : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ stringDispB1 s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispLimitB1 s p)) := by
  rw [dispLimitB1]
  have hsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
            (16 * (((n : ℝ) + 1) / (n : ℝ)) *
              ((n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))) ^ 4))
        atTop (nhds (∑ k ∈ Finset.Icc 1 s,
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 4 * (k : ℝ) ^ 4))) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden :
        Tendsto (fun n : ℕ ↦
            16 * (((n : ℝ) + 1) / (n : ℝ)) *
              ((n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))) ^ 4)
          atTop (nhds (16 * 1 * (Real.pi * (k : ℝ) / 2) ^ 4)) :=
      (tendsto_nat_add_one_div_nat.const_mul 16).mul
        ((tendsto_nat_mul_sin_div (Real.pi * (k : ℝ))).pow 4)
    have hlim := (tendsto_sin_sq_mode_arg k p).div hden
      (by have := Real.pi_ne_zero; positivity)
    have hval :
        Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (16 * 1 * (Real.pi * (k : ℝ) / 2) ^ 4) =
          Real.sin (Real.pi * (k : ℝ) * p) ^ 2 / (Real.pi ^ 4 * (k : ℝ) ^ 4) := by ring
    rwa [hval] at hlim
  refine hsum.congr fun n ↦ ?_
  rw [stringDispB1_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp

/-- Dominated convergence limit for `b_{K2}(n) / n³`:
`lim_{n → ∞} b_{K2}(n) / n³ = γ₂₂(s, p)`. -/
theorem tendsto_stringDispB2_div_n_cube (s : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ stringDispB2 s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispLimitB2 s p)) := by
  rw [dispLimitB2]
  have hsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          (∑ j ∈ (Finset.Icc 1 n).erase k,
            (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
              (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2)) / (n : ℝ) ^ 3)
        atTop (nhds (∑ k ∈ Finset.Icc 1 s, ∑' j : ℕ,
          if 1 ≤ j ∧ j ≠ k then
            2 * (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
              (Real.pi ^ 4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
          else 0)) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
    let f : ℕ → ℕ → ℝ := fun n j ↦
      if j ∈ (Finset.Icc 1 n).erase k then
        (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
          (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 * (n : ℝ) ^ 3)
      else 0
    let fLim : ℕ → ℝ := fun j ↦
      if 1 ≤ j ∧ j ≠ k then
        2 * (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
          (Real.pi ^ 4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)
      else 0
    let bound : ℕ → ℝ := fun j ↦
      if 1 ≤ j ∧ j ≠ k then 24 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 else 0
    have hpoint : ∀ j : ℕ, Tendsto (fun n ↦ f n j) atTop (nhds (fLim j)) := by
      intro j
      dsimp only [f, fLim]
      by_cases hjk : 1 ≤ j ∧ j ≠ k
      · rw [ite_eq_left hjk]
        have hjk_ne : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
          have : (j : ℝ) ≠ (k : ℝ) := by exact_mod_cast hjk.2
          rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) * ((j : ℝ) + (k : ℝ)) by ring]
          exact mul_ne_zero (sub_ne_zero.mpr this) (by positivity)
        have hkj_ne : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by
          intro h; apply hjk_ne; linear_combination -h
        have hden :
            Tendsto (fun n : ℕ ↦
                2 * ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 *
                  (((n : ℝ) + 1) ^ 2 *
                    (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                      Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)))) ^ 2)
              atTop (nhds (2 * (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2) ^ 2)) := by
          have h := ((tendsto_nat_div_nat_add_one.pow 3).const_mul 2).mul
            ((tendsto_nat_add_one_sq_mul_cos_sub_cos j k).pow 2)
          simpa using h
        have hdiv := (((tendsto_sin_sq_mode_arg j p).const_mul 2).add
          (tendsto_sin_sq_mode_arg k p)).div hden
          (by have := Real.pi_ne_zero; positivity)
        have hval :
            (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
              (2 * (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2) ^ 2) =
            2 * (2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 + Real.sin (Real.pi * (k : ℝ) * p) ^ 2) /
              (Real.pi ^ 4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2) := by
          have := Real.pi_ne_zero
          rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = -((j : ℝ) ^ 2 - (k : ℝ) ^ 2) by ring]
          field_simp
        rw [hval] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_ge_atTop (max j 1)] with n hn
        have hmem : j ∈ (Finset.Icc 1 n).erase k := Finset.mem_erase.mpr
          ⟨hjk.2, Finset.mem_Icc.mpr ⟨hjk.1, le_trans (le_max_left j 1) hn⟩⟩
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [Pi.div_apply]
        rw [ite_eq_left hmem]
        field_simp
      · rw [ite_eq_right hjk]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hnot : j ∉ (Finset.Icc 1 n).erase k := by
          simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [ite_eq_right hnot]
    have hbound_summable : Summable bound :=
      ((summable_one_div_sq_sub_sq k).mul_left 24).of_nonneg_of_le
        (fun j ↦ by dsimp only [bound]; split_ifs <;> positivity)
        (fun j ↦ by
          dsimp only [bound]
          split_ifs with hjk
          · have hge1 : (1 : ℝ) ≤ |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
              have hne_z : (j : ℤ) ^ 2 - (k : ℤ) ^ 2 ≠ 0 := by
                have : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast hjk.2
                have hfac : (j : ℤ) ^ 2 - (k : ℤ) ^ 2 =
                    ((j : ℤ) - (k : ℤ)) * ((j : ℤ) + (k : ℤ)) := by ring
                rw [hfac]
                exact mul_ne_zero (sub_ne_zero.mpr this) (by omega)
              have habs_z : (1 : ℤ) ≤ |(j : ℤ) ^ 2 - (k : ℤ) ^ 2| := Int.one_le_abs hne_z
              exact_mod_cast habs_z
            have hsq_ge : |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| ≤ ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
              have := mul_le_mul_of_nonneg_right hge1 (abs_nonneg ((j : ℝ) ^ 2 - (k : ℝ) ^ 2))
              simpa [sq_abs, sq] using this
            calc 24 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
                ≤ 24 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
              _ = 24 * (1 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2|) := by ring
          · simp)
    have hdom_ev : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ‖f n j‖ ≤ bound j := by
      filter_upwards [eventually_ge_atTop (4 * s)] with n hn4s j
      dsimp only [f, bound]
      split_ifs with hmem hjk
      · have hj_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hmem).2
        have hjk_ne : j ≠ k := (Finset.mem_erase.mp hmem).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Real.norm_of_nonneg (by positivity)]
        have hnum3 :
            2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
              Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 ≤ 3 := by
          linarith [Real.sin_sq_le_one (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)),
            Real.sin_sq_le_one (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))]
        by_cases hadd : j + k ≤ n + 1
        · have hcos := abs_cos_sub_cos_ge_of_add_le hj_mem.1 hk1 hjk_ne hadd
          have hdiff_ne : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
            have : (j : ℝ) ≠ (k : ℝ) := by exact_mod_cast hjk_ne
            rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) * ((j : ℝ) + (k : ℝ)) by ring]
            exact mul_ne_zero (sub_ne_zero.mpr this) (by positivity)
          have hcos_sq :
              4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 / ((n : ℝ) + 1) ^ 4 ≤
                (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                  Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hcos 2
            rw [sq_abs] at hsq
            convert hsq using 1
            rw [div_pow, mul_pow, sq_abs]; ring
          have hn_half : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hn_pos]
            linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
          calc (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                  Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
                (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                  Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 * (n : ℝ) ^ 3)
              ≤ 3 / (2 * ((n : ℝ) + 1) *
                  (4 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 / ((n : ℝ) + 1) ^ 4) * (n : ℝ) ^ 3) :=
                div_le_div₀ zero_le_three hnum3 (by positivity)
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hcos_sq (by positivity)) (by positivity))
            _ = (((n : ℝ) + 1) / (n : ℝ)) ^ 3 * (3 / (8 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)) := by
                field_simp; ring
            _ ≤ 2 ^ 3 * (3 / (8 * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2)) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hn_half 3) (by positivity)
            _ = 3 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by field_simp; ring
            _ ≤ 24 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 :=
                div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
        · push Not at hadd
          have hcos := abs_cos_sub_cos_ge_of_add_gt hk1 hks hj_mem.2 hadd (by omega)
          have hcos_sq : (1 : ℝ) / 4 ≤
              (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hcos 2
            rw [sq_abs] at hsq; linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
          have hj_gt : k < j := by omega
          have hsq_diff_le : ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) ^ 4 := by
            have h0 : 0 ≤ (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
              have : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_gt.le
              nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
            have hle_n2 : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
              have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_mem.2
              nlinarith [sq_nonneg (k : ℝ), show (0 : ℝ) ≤ (j : ℝ) by positivity]
            calc ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2
                ≤ ((n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 hle_n2 2
              _ = (n : ℝ) ^ 4 := by ring
          calc (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
                  Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
                (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                  Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2 * (n : ℝ) ^ 3)
              ≤ 3 / (2 * ((n : ℝ) + 1) * ((1 : ℝ) / 4) * (n : ℝ) ^ 3) :=
                div_le_div₀ zero_le_three hnum3 (by positivity)
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hcos_sq (by positivity)) (by positivity))
            _ ≤ 6 / (n : ℝ) ^ 4 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [pow_pos hn_pos 3]
            _ ≤ 24 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
                have hdiff_pos : 0 < ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
                  have : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hj_gt
                  have : 0 < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
                  positivity
                rw [div_le_div_iff₀ (by positivity) hdiff_pos]
                nlinarith
      · exfalso; simp only [Finset.mem_erase, Finset.mem_Icc] at hmem; omega
      · rw [norm_zero]; positivity
      · simp
    have htsum := tendsto_tsum_of_dominated_convergence hbound_summable hpoint hdom_ev
    refine htsum.congr fun n ↦ ?_
    rw [tsum_eq_sum (s := (Finset.Icc 1 n).erase k)
      (fun j hj ↦ by dsimp only [f]; rw [ite_eq_right hj]), Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [f]; rw [ite_eq_left hj, div_div]
  refine hsum.congr fun n ↦ ?_
  rw [stringDispB2_def, Finset.sum_div]

/-- Eq. (66): `lim_{n → ∞} b_{K3}(n) / n³ = γ₂₃(s, p)` for any `p` with
`sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringDispB3_div_n_cube (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringDispB3 s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispLimitB3 s p)) := by
  rw [dispLimitB3]
  have hsum :
      Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 s,
          ((((n : ℝ) + 1) / (n : ℝ)) ^ 3 /
              (2 * Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)) *
            (∑ j ∈ (Finset.Icc 1 n).erase k,
              Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
                (((n : ℝ) + 1) ^ 2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                  Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2)
        atTop
        (nhds (∑ k ∈ Finset.Icc 1 s,
          (1 / (2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) *
            (∑' j : ℕ,
              if 1 ≤ j ∧ j ≠ k then
                2 * Real.sin (Real.pi * (j : ℝ) * p) ^ 2 /
                  (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))
              else 0) ^ 2)) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
    have hne := hp k hk
    have hpref :
        Tendsto
          (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) ^ 3 /
              (2 * Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2))
          atTop
          (nhds (1 ^ 3 / (2 * Real.sin (Real.pi * (k : ℝ) * p) ^ 2))) :=
      (tendsto_nat_add_one_div_nat.pow 3).div
        ((tendsto_sin_sq_mode_arg k p).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))
    rw [one_pow] at hpref
    exact hpref.mul ((tendsto_inner_cot_sum hk1 hks p).pow 2)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [stringDispB3_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set S := ∑ j ∈ (Finset.Icc 1 n).erase k,
    Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
      (((n : ℝ) + 1) ^ 2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))
  have hS :
      (∑ j ∈ (Finset.Icc 1 n).erase k,
        Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
          (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) =
      ((n : ℝ) + 1) * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [hS]; field_simp

/-- Total asymptotic displacement `b`-slope limit (Eq. (68)):
`lim_{n → ∞} b_K(n) / n³ = γ₂(s, p)` for any `p` with `sin(π k p) ≠ 0` (`1 ≤ k ≤ s`). -/
theorem tendsto_stringDispB_div_n_cube (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ stringDispB s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispLimitB s p)) := by
  rw [dispLimitB]
  have hlim := ((tendsto_stringDispB1_div_n_cube s p).add
    (tendsto_stringDispB2_div_n_cube s p)).add
    (tendsto_stringDispB3_div_n_cube s hp)
  refine hlim.congr fun n ↦ ?_
  rw [stringDispB_def]; ring

end DisplacementLimits

end Papers.arxiv_2505_15640

end

end
