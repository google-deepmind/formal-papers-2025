module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.DoubleSidedDensity

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.WhittakerMellin
import PaperLib.Analysis.SpecialFunctions.WhittakerConnection
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2510_01211.OneSidedSeries
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Double-Sided Tempered Stable Series Expansion (Proposition 3.4, Iterated Form)

Formalization of the inner $n_1$-summation and iterated double-sided tempered stable series
expansion in Section 3.3 (`sections/3_series_ts_new_notations.tex`, lines 502–585) of Agazzotti
and Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms:

- **Proposition 3.4** (`\label{prop:series_density_GTS}`, `\eqref{eq:serie-gts-density}`):
  - `hasSum_tsDensity_inner_n1`: inner $n_1$-summation for fixed $(n_2, n_3)$ via Kummer's
    connection formula (`Complex.kummerU_ofReal_eq_kummerM_add`) for $n_3 \ge 1$ and
    `tsDensityCoeffOne_n3_zero` for $n_3 = 0$.
  - `hasSum_tsDensity_iterated_series`, `tsDensity_eq_tsum_iterated`: iterated series expansion
    under the sharp non-resonance condition `IsNonResonantBetaPair`.

Unconditional triple-series convergence (`IsDiophantineBetaPair`), Corollary 3.0.1, and compiled
source discrepancy witnesses live in `Papers/arxiv_2510_01211/DoubleSidedTripleSeries.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Elementary Gamma, Pochhammer, and Kummer-integral helpers -/

private lemma hasSum_pow_div_factorial_exp (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r

private lemma ascPochhammer_eval_ofReal (r : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    push_cast; rfl

private lemma ascPochhammer_eval_ne_zero_of_ne_neg_nat {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) (n : ℕ) : (ascPochhammer ℝ n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_ne_zero ih fun h ↦ hx n (by linarith)

private lemma Gamma_sub_nat_eq (z : ℝ) (hz : ∀ m : ℤ, z ≠ m) (n : ℕ) :
    Real.Gamma (z - n) = (-1 : ℝ) ^ n * Real.Gamma z / (ascPochhammer ℝ n).eval (1 - z) := by
  have h1z : ∀ k : ℕ, 1 - z ≠ -(k : ℝ) := fun k hk ↦ hz (k + 1 : ℤ) (by push_cast; linarith)
  have hpoch := ascPochhammer_eval_ne_zero_of_ne_neg_nat h1z
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z - ((n + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦
      hz (n + 1 : ℤ) (by push_cast at h ⊢; linarith)
    have hrec : Real.Gamma (z - ((n + 1 : ℕ) : ℝ)) * (z - ((n + 1 : ℕ) : ℝ)) =
        Real.Gamma (z - n) := by
      rw [mul_comm, ← Real.Gamma_add_one hne]; congr 1; push_cast; ring
    rw [eq_div_of_mul_eq hne hrec, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      show z - ((n + 1 : ℕ) : ℝ) = -((1 - z) + n) by push_cast; ring, pow_succ]
    have hden2 : (1 - z) + n ≠ 0 := fun h ↦ h1z n (by linarith)
    field_simp [hpoch n, hden2]

private lemma abs_inv_Gamma_add_one_mul_Gamma_neg_le (a : ℝ) :
    |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹| ≤ Real.pi⁻¹ := by
  by_cases h0 : Real.Gamma (1 + a) * Real.Gamma (-a) = 0
  · rw [h0, inv_zero, abs_zero]; positivity
  have href := Real.Gamma_mul_Gamma_one_sub (-a)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at href
  have hmul : Real.Gamma (1 + a) * Real.Gamma (-a) = -(Real.pi / Real.sin (Real.pi * a)) := by
    rw [mul_comm]; exact href
  rw [hmul, inv_neg, inv_div, abs_neg, abs_div, abs_of_pos Real.pi_pos, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr Real.pi_pos.le) (Real.abs_sin_le_one _)

private lemma abs_inv_Gamma_neg_le {b : ℝ} (hb : 0 < b) :
    |(Real.Gamma (-b))⁻¹| ≤ Real.pi⁻¹ * Real.Gamma (1 + b) := by
  by_cases hGb0 : Real.Gamma (-b) = 0
  · rw [hGb0, inv_zero, abs_zero]; positivity
  have href := Real.Gamma_mul_Gamma_one_sub (-b)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at href
  have hG1b : 0 < Real.Gamma (1 + b) := Real.Gamma_pos_of_pos (by linarith)
  have hinv : (Real.Gamma (-b))⁻¹ = -(Real.sin (Real.pi * b) / Real.pi) * Real.Gamma (1 + b) := by
    rw [eq_div_of_mul_eq hG1b.ne' href, inv_div, div_neg, div_div_eq_mul_div]; ring
  rw [hinv, abs_mul, abs_neg, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hG1b, div_eq_mul_inv]
  calc |Real.sin (Real.pi * b)| * Real.pi⁻¹ * Real.Gamma (1 + b)
      ≤ 1 * Real.pi⁻¹ * Real.Gamma (1 + b) := by gcongr; exact Real.abs_sin_le_one _
    _ = Real.pi⁻¹ * Real.Gamma (1 + b) := by ring

private lemma Gamma_le_one_of_Icc {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : Real.Gamma u ≤ 1 := by
  simpa [Real.Gamma_one, Real.Gamma_two] using
    Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 2) (by simp) (by simp) ⟨hu1, hu2⟩

private lemma Gamma_le_factorial_of_Icc {s y : ℝ} (hs1 : 1 ≤ s) (hsy : s ≤ 1 + y) :
    Real.Gamma s ≤ ((Nat.floor y + 1).factorial : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  let m : ℕ := Nat.floor y
  let u : ℝ := 1 + y - m
  have hu1 : 1 ≤ u := by dsimp [u, m]; linarith [Nat.floor_le hy0]
  have hu2 : u ≤ 2 := by dsimp [u, m]; linarith [Nat.lt_floor_add_one y]
  have hprod : Real.Gamma (1 + y) = (∏ j ∈ Finset.range m, (u + (j : ℝ))) * Real.Gamma u := by
    have h := Real.prod_range_add_mul_Gamma (by linarith : 0 < u) m
    rw [show u + m = 1 + y by dsimp [u, m]; ring] at h; exact h.symm
  have hfac : ((m + 1).factorial : ℝ) = ∏ j ∈ Finset.range m, (2 + (j : ℝ)) := by
    clear hprod; induction m with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]; push_cast; ring
  have hG1y : Real.Gamma (1 + y) ≤ ((m + 1).factorial : ℝ) := by
    rw [hprod]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Gamma_le_one_of_Icc hu1 hu2)).trans ?_
    rw [hfac]; exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun _ _ ↦ by linarith)
  have hconv := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 1 + y)
    (by simp) (by simp; linarith) ⟨hs1, hsy⟩
  rw [Real.Gamma_one] at hconv
  exact hconv.trans (max_le (by exact_mod_cast (m + 1).factorial_pos) hG1y)

private lemma rpow_le_lin_add_const {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) :
    ∃ C ≥ 0, ∀ y ≥ 0, y ^ β ≤ c * y + C := by
  let R : ℝ := max 1 (c⁻¹ ^ (1 - β)⁻¹)
  have hR0 : 0 ≤ R := by positivity
  refine ⟨R ^ β, Real.rpow_nonneg hR0 _, fun y hy ↦ ?_⟩
  rcases le_or_gt y R with hyR | hyR
  · have := Real.rpow_le_rpow hy hyR hβ0.le; linarith [mul_nonneg hc.le hy]
  · have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
    have hc_pow : c⁻¹ ≤ R ^ (1 - β) := by
      have h1 := Real.rpow_le_rpow (by positivity) (le_max_right 1 (c⁻¹ ^ (1 - β)⁻¹)) h1mb.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1mb.ne', Real.rpow_one] at h1
    have hle : c⁻¹ * y ^ β ≤ y := by
      calc c⁻¹ * y ^ β ≤ y ^ (1 - β) * y ^ β :=
            by gcongr; exact hc_pow.trans (Real.rpow_le_rpow hR0 hyR.le h1mb.le)
        _ = y := by rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
    have hcy : y ^ β ≤ c * y :=
      (by field_simp [hc.ne'] : y ^ β = c * (c⁻¹ * y ^ β)) ▸ mul_le_mul_of_nonneg_left hle hc.le
    linarith [Real.rpow_nonneg hR0 β]

private lemma summable_floor_mul_factorial_div_factorial_mul_pow {β R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 ≤ R) (τ : ℕ) :
    Summable fun n : ℕ ↦
      ((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * R ^ n * (n : ℝ) ^ τ := by
  let M : ℝ := max 1 R; let c : ℝ := (1 + β) / 2; let d : ℝ := 1 - c
  have hcβ : β < c := by dsimp [c]; linarith
  have hd : 0 < d := by dsimp [d, c]; linarith
  let K : ℕ := Nat.ceil (2 / d) + 1
  have hKd : 2 ≤ (K : ℝ) * d :=
    (div_le_iff₀ hd).mp ((Nat.le_ceil (2 / d)).trans (by norm_cast; omega))
  let A : ℝ := (4 * M) ^ K
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (K : ℝ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 / (c - β))
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((A + 1) / c)
  refine Summable.of_norm_bounded_eventually_nat
    (summable_pow_mul_geometric_of_norm_lt_one τ (r := (1 / 4 : ℝ)) (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop (max N₁ (max N₂ N₃))] with n hn
  have hn1 : (K : ℝ) ≤ n := hN₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hn2 : 2 / (c - β) ≤ n :=
    hN₂.trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn3 : (A + 1) / c ≤ n :=
    hN₃.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  let m : ℕ := Nat.floor (β * n) + 1; let k : ℕ := Nat.floor (d * n); let p : ℕ := n - k
  have hk_le_n : k ≤ n := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ d * n)).trans
      (by dsimp [d, c]; nlinarith [Nat.cast_nonneg (α := ℝ) n] : d * n ≤ n)
  have hm_le_p : m ≤ p := by
    have h1 : (m : ℝ) ≤ β * n + 1 := by
      dsimp [m]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ β * n)]
    have h2 : 2 ≤ (c - β) * n := by linarith [(div_le_iff₀ (sub_pos.mpr hcβ)).mp hn2]
    have h3 : (k : ℝ) ≤ d * n := Nat.floor_le (by positivity)
    exact_mod_cast (show (m : ℝ) ≤ ((n - k : ℕ) : ℝ) by
      rw [Nat.cast_sub hk_le_n]; dsimp [d, c] at h2 h3 ⊢; linarith)
  have hKk_ge_n : n ≤ K * k := by
    have h1 := Nat.sub_one_lt_floor (d * n)
    have h2 : (K : ℝ) * (d * n - 1) ≤ (K : ℝ) * k :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg K)
    exact_mod_cast (by push_cast; nlinarith : (n : ℝ) ≤ ((K * k : ℕ) : ℝ))
  have hp_ge_A : ∀ j ∈ Finset.Ico (p + 1) (n + 1), A ≤ (j : ℝ) := fun j hj ↦ by
    have h1 : (k : ℝ) ≤ d * n := Nat.floor_le (by positivity)
    have h2 : A + 1 ≤ c * n := by linarith [(div_le_iff₀ (by dsimp [c]; linarith)).mp hn3]
    have h3 : A ≤ (p : ℝ) := by dsimp [p]; rw [Nat.cast_sub hk_le_n]; dsimp [d] at h1; linarith
    have h4 : (p : ℝ) ≤ j := by exact_mod_cast (by have := (Finset.mem_Ico.mp hj).1; omega : p ≤ j)
    linarith
  have hfac_prod : m.factorial * (∏ j ∈ Finset.Ico (p + 1) (n + 1), j) ≤ n.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial m, ← Finset.prod_Ico_id_eq_factorial n]
    have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (p + 1) (n + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Ico] at hj1 hj2; omega
    rw [← Finset.prod_union hdisj]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun j hj ↦ by simp only [Finset.mem_union, Finset.mem_Ico] at hj ⊢; omega)
      (fun j hj _ ↦ by simp only [Finset.mem_Ico] at hj; omega)
  have hM1 : 1 ≤ M := le_max_left 1 R
  have hprod_ge : (4 * M) ^ n ≤ ∏ j ∈ Finset.Ico (p + 1) (n + 1), (j : ℝ) := by
    calc (4 * M) ^ n ≤ (4 * M) ^ (K * k) := pow_le_pow_right₀ (by linarith) hKk_ge_n
      _ = A ^ k := by dsimp [A]; rw [pow_mul]
      _ = ∏ _ ∈ Finset.Ico (p + 1) (n + 1), A := by
          rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
      _ ≤ ∏ j ∈ Finset.Ico (p + 1) (n + 1), (j : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hp_ge_A
  have hfac_ge : (m.factorial : ℝ) * (4 * M) ^ n ≤ (n.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)).trans
      (by rw [← Nat.cast_prod, ← Nat.cast_mul]; exact_mod_cast hfac_prod)
  have hdiv_le : (m.factorial : ℝ) / (n.factorial : ℝ) * R ^ n ≤ (1 / 4 : ℝ) ^ n := by
    have h1 : (m.factorial : ℝ) / (n.factorial : ℝ) ≤ ((4 * M) ^ n)⁻¹ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      exact hfac_ge
    calc (m.factorial : ℝ) / (n.factorial : ℝ) * R ^ n ≤ ((4 * M) ^ n)⁻¹ * M ^ n :=
          mul_le_mul h1 (pow_le_pow_left₀ hR (le_max_right _ _) _) (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) ^ n := by
          rw [mul_pow, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero n (by positivity)),
            one_div, inv_pow]
  rw [Real.norm_of_nonneg (by positivity), mul_comm ((n : ℝ) ^ τ)]
  exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)

private lemma integral_Ioi_exp_neg_mul_rpow_add_rpow_eq_kummerU
    {x u a b : ℝ} (hx : 0 < x) (hu : 0 < u) (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ a * (u + t) ^ b =
      Real.Gamma (1 + a) * u ^ (1 + a + b) *
        (Complex.kummerU ((1 + a : ℝ) : ℂ) ((2 + a + b : ℝ) : ℂ) ((u * x : ℝ) : ℂ)).re := by
  have hint :=
    Real.integral_Ioi_exp_neg_mul_rpow_add_rpow hx hu (1 + b) (by linarith : 0 < 1 + a)
  have hrew : (∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-x * y) * (u + y) ^ (1 + b - 1) * y ^ (1 + a - 1)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ a * (u + t) ^ b :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_left, add_sub_cancel_left]; ring
  rw [hrew, Real.whittakerW_eq_kummerU (by linarith : 0 < (1 + b + (1 + a) - 1) / 2 -
      (1 + b - (1 + a)) / 2 + 1 / 2) (mul_pos hx hu)] at hint
  rw [show (1 + b + (1 + a) - 1) / 2 - (1 + b - (1 + a)) / 2 + 1 / 2 = 1 + a by ring,
    show 1 + 2 * ((1 + b + (1 + a) - 1) / 2) = 2 + a + b by ring,
    show -(1 + b + (1 + a)) / 2 = -(2 + a + b) / 2 by ring,
    show (1 + b + (1 + a)) / 2 - 1 = (a + b) / 2 by ring,
    show (1 + b + (1 + a) - 1) / 2 + 1 / 2 = (2 + a + b) / 2 by ring] at hint
  have hexp : Real.exp (u * x / 2) * Real.exp (-(u * x) / 2) = 1 := by
    rw [← Real.exp_add, show u * x / 2 + -(u * x) / 2 = 0 by ring, Real.exp_zero]
  have hx1 : x ^ (-(2 + a + b) / 2) * x ^ ((2 + a + b) / 2) = 1 := by
    rw [← Real.rpow_add hx, show -(2 + a + b) / 2 + (2 + a + b) / 2 = 0 by ring, Real.rpow_zero]
  have hu1 : u ^ ((a + b) / 2) * u ^ ((2 + a + b) / 2) = u ^ (1 + a + b) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  rw [hint, Real.mul_rpow hx.le hu.le, mul_comm x u]
  calc Real.Gamma (1 + a) * x ^ (-(2 + a + b) / 2) * u ^ ((a + b) / 2) *
          Real.exp (u * x / 2) *
          (Real.exp (-(u * x) / 2) * (x ^ ((2 + a + b) / 2) * u ^ ((2 + a + b) / 2)) *
            (Complex.kummerU ((1 + a : ℝ) : ℂ) ((2 + a + b : ℝ) : ℂ) ((u * x : ℝ) : ℂ)).re)
      = Real.Gamma (1 + a) * (u ^ ((a + b) / 2) * u ^ ((2 + a + b) / 2)) *
          (x ^ (-(2 + a + b) / 2) * x ^ ((2 + a + b) / 2)) *
          (Real.exp (u * x / 2) * Real.exp (-(u * x) / 2)) *
          (Complex.kummerU ((1 + a : ℝ) : ℂ) ((2 + a + b : ℝ) : ℂ) ((u * x : ℝ) : ℂ)).re := by
          ring
    _ = _ := by rw [hu1, hx1, hexp]; simp only [mul_one]

/-! ### Part 2: Proposition 3.4 — Inner $n_1$-summation and iterated series -/

/-- Inner $n_1$-summation identity for `(tsDensityCoeffOne, tsDensityCoeffTwo)` with general shape
parameters $a > 0$, $b \in \mathbb{R}$ satisfying $a + b \notin \mathbb{Z}$, used for both
double-sided density expansions ($b = \beta_- n_3 > 0$) and analytic-continuation option-pricing
fibers ($b \in (-a - 2, -a - 1)$). -/
theorem hasSum_tsDensityCoeffOne_two_eq_integral {a b ubarLam x : ℝ} (ha : 0 < a)
    (hubar : 0 < ubarLam) (hx : 0 < x) (hab : ∀ m : ℤ, a + b ≠ m) :
    HasSum (fun n₁ : ℕ ↦ (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
        (tsDensityCoeffOne a b ubarLam n₁ 1 1 x + tsDensityCoeffTwo a b ubarLam n₁ 1 1 x))
      ((1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * u) * u ^ a * (ubarLam + u) ^ b) := by
  by_cases hGa : Real.Gamma (-a) = 0
  · have hzero : ∀ n₁ : ℕ, (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
        (tsDensityCoeffOne a b ubarLam n₁ 1 1 x + tsDensityCoeffTwo a b ubarLam n₁ 1 1 x) = 0 :=
      fun n₁ ↦ by
        simp [tsDensityCoeffOne_def, tsDensityCoeffTwo_def, hGa]
    simp_rw [hzero]; simp only [hGa, zero_mul, div_zero]; exact hasSum_zero
  have hGa1 : Real.Gamma (1 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hk_conn := Complex.kummerU_ofReal_eq_kummerM_add
    (a := ((1 + a : ℝ) : ℂ)) (b := ((2 + a + b : ℝ) : ℂ)) (by simp; linarith)
    (fun k h ↦ hab (k - 2) (by
      have hre : 2 + a + b = (k : ℝ) := by simpa using congrArg Complex.re h
      push_cast; linarith)) (mul_pos hubar hx)
  have hb₁_ne : ∀ n₁ : ℕ, ((2 + a + b : ℝ) : ℂ) + n₁ ≠ 0 := fun n₁ h ↦ by
    have hre : 2 + a + b + n₁ = 0 := by simpa using congrArg Complex.re h
    exact hab (-2 - (n₁ : ℤ)) (by push_cast; linarith)
  have hb₂_ne : ∀ n₁ : ℕ, ((-a - b : ℝ) : ℂ) + n₁ ≠ 0 := fun n₁ h ↦ by
    have hre : -a - b + n₁ = 0 := by simpa using congrArg Complex.re h
    exact hab n₁ (by push_cast; linarith)
  have hM1 := Complex.hasSum_kummerM ((1 + a : ℝ) : ℂ) hb₁_ne ((ubarLam * x : ℝ) : ℂ)
  have hM2 := Complex.hasSum_kummerM ((-b : ℝ) : ℂ) hb₂_ne ((ubarLam * x : ℝ) : ℂ)
  rw [show 1 - ((2 + a + b : ℝ) : ℂ) = ((-1 - a - b : ℝ) : ℂ) by push_cast; ring,
    show ((1 + a : ℝ) : ℂ) - ((2 + a + b : ℝ) : ℂ) + 1 = ((-b : ℝ) : ℂ) by push_cast; ring,
    show ((2 + a + b : ℝ) : ℂ) - 1 = ((1 + a + b : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) - ((2 + a + b : ℝ) : ℂ) = ((-a - b : ℝ) : ℂ) by push_cast; ring] at hk_conn
  let c₁ : ℝ := ubarLam ^ (1 + a + b) / Real.Gamma (-a) *
    (Real.Gamma (1 + a + b) / Real.Gamma (1 + a) * (ubarLam * x) ^ (-1 - a - b))
  let c₂ : ℝ :=
    ubarLam ^ (1 + a + b) / Real.Gamma (-a) * (Real.Gamma (-1 - a - b) / Real.Gamma (-b))
  have hs1_re := Complex.reCLM.hasSum ((hM2.mul_left (c₁ : ℂ)).add (hM1.mul_left (c₂ : ℂ)))
  have hint_eq := integral_Ioi_exp_neg_mul_rpow_add_rpow_eq_kummerU (b := b) hx hubar ha
  have hlim_eq :
      (Complex.reCLM ((c₁ : ℂ) * Complex.kummerM ((-b : ℝ) : ℂ) ((-a - b : ℝ) : ℂ)
          ((ubarLam * x : ℝ) : ℂ) +
        (c₂ : ℂ) * Complex.kummerM ((1 + a : ℝ) : ℂ) ((2 + a + b : ℝ) : ℂ)
          ((ubarLam * x : ℝ) : ℂ))) =
      (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * u) * u ^ a * (ubarLam + u) ^ b := by
    rw [Complex.reCLM_apply]
    have hk_eq : (c₁ : ℂ) * Complex.kummerM ((-b : ℝ) : ℂ) ((-a - b : ℝ) : ℂ)
          ((ubarLam * x : ℝ) : ℂ) +
        (c₂ : ℂ) * Complex.kummerM ((1 + a : ℝ) : ℂ) ((2 + a + b : ℝ) : ℂ)
          ((ubarLam * x : ℝ) : ℂ) =
        ((ubarLam ^ (1 + a + b) / Real.Gamma (-a) : ℝ) : ℂ) *
          Complex.kummerU ((1 + a : ℝ) : ℂ) ((2 + a + b : ℝ) : ℂ) ((ubarLam * x : ℝ) : ℂ) := by
      rw [hk_conn]; dsimp only [c₁, c₂]
      rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal, ← Complex.ofReal_cpow (mul_pos hubar hx).le]
      push_cast; ring
    rw [hk_eq, Complex.re_ofReal_mul, hint_eq]
    field_simp [hGa, hGa1]
  have hterm_eq : ∀ n₁ : ℕ,
      (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
        (tsDensityCoeffOne a b ubarLam n₁ 1 1 x + tsDensityCoeffTwo a b ubarLam n₁ 1 1 x) =
      Complex.reCLM ((c₁ : ℂ) * ((ascPochhammer ℂ n₁).eval ((-b : ℝ) : ℂ) /
          ((ascPochhammer ℂ n₁).eval ((-a - b : ℝ) : ℂ) * (n₁.factorial : ℂ)) *
          ((ubarLam * x : ℝ) : ℂ) ^ n₁) +
        (c₂ : ℂ) * ((ascPochhammer ℂ n₁).eval ((1 + a : ℝ) : ℂ) /
          ((ascPochhammer ℂ n₁).eval ((2 + a + b : ℝ) : ℂ) * (n₁.factorial : ℂ)) *
          ((ubarLam * x : ℝ) : ℂ) ^ n₁)) := fun n₁ ↦ by
    rw [Complex.reCLM_apply, ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal,
      ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
    have hG_one : Real.Gamma (1 - (n₁ : ℝ) + a + b) =
        (-1 : ℝ) ^ n₁ * Real.Gamma (1 + a + b) / (ascPochhammer ℝ n₁).eval (-a - b) := by
      have h := Gamma_sub_nat_eq (1 + a + b)
        (fun m hm ↦ hab (m - 1) (by push_cast; linarith)) n₁
      rwa [show 1 + a + b - (n₁ : ℝ) = 1 - (n₁ : ℝ) + a + b by ring,
        show 1 - (1 + a + b) = -a - b by ring] at h
    have hG_two : Real.Gamma (-1 - (n₁ : ℝ) - a - b) =
        (-1 : ℝ) ^ n₁ * Real.Gamma (-1 - a - b) / (ascPochhammer ℝ n₁).eval (2 + a + b) := by
      have h := Gamma_sub_nat_eq (-1 - a - b)
        (fun m hm ↦ hab (-1 - m) (by push_cast; linarith)) n₁
      rwa [show -1 - a - b - (n₁ : ℝ) = -1 - (n₁ : ℝ) - a - b by ring,
        show 1 - (-1 - a - b) = 2 + a + b by ring] at h
    have hpoch_1a : (ascPochhammer ℝ n₁).eval (1 + a) =
        Real.Gamma (1 + (n₁ : ℝ) + a) / Real.Gamma (1 + a) := by
      rw [← Real.Gamma_add_nat_div_Gamma_eq (1 + a) (fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]), show 1 + a + n₁ = 1 + (n₁ : ℝ) + a by ring]
    have hpoch_neg_ab_ne := ascPochhammer_eval_ne_zero_of_ne_neg_nat (x := -a - b)
      (fun k hk ↦ hab k (by push_cast; linarith)) n₁
    have hpoch_2ab_ne := ascPochhammer_eval_ne_zero_of_ne_neg_nat (x := 2 + a + b)
      (fun k hk ↦ hab (-2 - (k : ℤ)) (by push_cast; linarith)) n₁
    have hux_pow : ubarLam ^ (1 + a + b) * (ubarLam * x) ^ (-1 - a - b) * (ubarLam * x) ^ n₁ =
        ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b) := by
      rw [Real.mul_rpow hubar.le hx.le, mul_pow, ← Real.rpow_natCast ubarLam n₁,
        ← Real.rpow_natCast x n₁]
      calc ubarLam ^ (1 + a + b) * (ubarLam ^ (-1 - a - b) * x ^ (-1 - a - b)) *
              (ubarLam ^ (n₁ : ℝ) * x ^ (n₁ : ℝ))
          = (ubarLam ^ (1 + a + b) * ubarLam ^ (-1 - a - b)) * ubarLam ^ (n₁ : ℝ) *
              (x ^ (-1 - a - b) * x ^ (n₁ : ℝ)) := by ring
        _ = ubarLam ^ (n₁ : ℝ) * x ^ (-1 + (n₁ : ℝ) - a - b) := by
            rw [← Real.rpow_add hubar, show 1 + a + b + (-1 - a - b) = 0 by ring, Real.rpow_zero,
              one_mul, ← Real.rpow_add hx,
              show -1 - a - b + (n₁ : ℝ) = -1 + (n₁ : ℝ) - a - b by ring]
    have hu2_pow : ubarLam ^ (1 + a + b) * (ubarLam * x) ^ n₁ =
        ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁ := by
      rw [mul_pow, ← Real.rpow_natCast ubarLam n₁, ← mul_assoc, ← Real.rpow_add hubar]
      congr 1; congr 1; ring
    have hfac : (n₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n₁.factorial_ne_zero
    have hsq : (-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ n₁ = 1 := by rw [← mul_pow]; simp
    have hcoeff1 : c₁ * ((ascPochhammer ℝ n₁).eval (-b) /
          ((ascPochhammer ℝ n₁).eval (-a - b) * (n₁.factorial : ℝ)) * (ubarLam * x) ^ n₁) =
        (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffOne a b ubarLam n₁ 1 1 x := by
      rw [tsDensityCoeffOne_def]
      simp only [Nat.cast_one, mul_one, hG_one]
      dsimp only [c₁]
      calc (ubarLam ^ (1 + a + b) / Real.Gamma (-a) *
              (Real.Gamma (1 + a + b) / Real.Gamma (1 + a) * (ubarLam * x) ^ (-1 - a - b))) *
              ((ascPochhammer ℝ n₁).eval (-b) /
                ((ascPochhammer ℝ n₁).eval (-a - b) * (n₁.factorial : ℝ)) * (ubarLam * x) ^ n₁)
          = (ubarLam ^ (1 + a + b) * (ubarLam * x) ^ (-1 - a - b) * (ubarLam * x) ^ n₁) *
              ((ascPochhammer ℝ n₁).eval (-b) * Real.Gamma (1 + a + b) /
                (Real.Gamma (1 + a) * Real.Gamma (-a) * (ascPochhammer ℝ n₁).eval (-a - b) *
                  (n₁.factorial : ℝ))) := by field_simp [hGa, hGa1, hpoch_neg_ab_ne, hfac]
        _ = (ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b)) *
              ((ascPochhammer ℝ n₁).eval (-b) * Real.Gamma (1 + a + b) /
                (Real.Gamma (1 + a) * Real.Gamma (-a) * (ascPochhammer ℝ n₁).eval (-a - b) *
                  (n₁.factorial : ℝ))) * ((-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ n₁) := by
            rw [hux_pow, hsq, mul_one]
        _ = _ := by field_simp [hGa, hGa1, hpoch_neg_ab_ne, hfac]
    have hcoeff2 : c₂ * ((ascPochhammer ℝ n₁).eval (1 + a) /
          ((ascPochhammer ℝ n₁).eval (2 + a + b) * (n₁.factorial : ℝ)) * (ubarLam * x) ^ n₁) =
        (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffTwo a b ubarLam n₁ 1 1 x := by
      rw [tsDensityCoeffTwo_def]
      simp only [Nat.cast_one, mul_one, hG_two, hpoch_1a]
      by_cases hGb : Real.Gamma (-b) = 0
      · simp [c₂, hGb]
      · dsimp only [c₂]
        calc (ubarLam ^ (1 + a + b) / Real.Gamma (-a) *
              (Real.Gamma (-1 - a - b) / Real.Gamma (-b))) *
                ((Real.Gamma (1 + (n₁ : ℝ) + a) / Real.Gamma (1 + a)) /
                  ((ascPochhammer ℝ n₁).eval (2 + a + b) * (n₁.factorial : ℝ)) *
                  (ubarLam * x) ^ n₁)
            = (ubarLam ^ (1 + a + b) * (ubarLam * x) ^ n₁) *
                (Real.Gamma (-1 - a - b) * Real.Gamma (1 + (n₁ : ℝ) + a) /
                  (Real.Gamma (-a) * Real.Gamma (1 + a) * Real.Gamma (-b) *
                    (ascPochhammer ℝ n₁).eval (2 + a + b) * (n₁.factorial : ℝ))) := by
                field_simp [hGa, hGa1, hGb, hpoch_2ab_ne, hfac]
          _ = (ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁) *
                (Real.Gamma (-1 - a - b) * Real.Gamma (1 + (n₁ : ℝ) + a) /
                  (Real.Gamma (-a) * Real.Gamma (1 + a) * Real.Gamma (-b) *
                    (ascPochhammer ℝ n₁).eval (2 + a + b) * (n₁.factorial : ℝ))) *
                ((-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ n₁) := by rw [hu2_pow, hsq, mul_one]
          _ = _ := by field_simp [hGa, hGa1, hGb, hpoch_2ab_ne, hfac]
    rw [mul_add, ← hcoeff1, ← hcoeff2]
  rw [hlim_eq] at hs1_re
  exact hs1_re.congr_fun hterm_eq

private lemma hasSum_tsDensity_inner_n1_pos {αPos βPos αNeg βNeg ubarLam x : ℝ}
    (hβPos0 : 0 < βPos) (_hβNeg0 : 0 < βNeg) (hubar : 0 < ubarLam) (hx : 0 < x)
    {n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) (_hn₃ : 1 ≤ n₃)
    (hnr : ∀ m : ℤ, (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg ≠ m) :
    HasSum (fun n₁ : ℕ ↦ tsDensitySeriesTerm αPos βPos αNeg βNeg ubarLam n₁ n₂ n₃ x)
      (((-1 : ℝ) ^ (n₂ + n₃) * tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ n₃ /
          ((n₂.factorial : ℝ) * n₃.factorial)) *
        (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * n₃)) := by
  have ha : 0 < βPos * n₂ := mul_pos hβPos0 (by exact_mod_cast hn₂)
  have hs := (hasSum_tsDensityCoeffOne_two_eq_integral (a := βPos * n₂) (b := βNeg * n₃)
    ha hubar hx (fun m h ↦ hnr m (by linarith))).mul_left
    ((-1 : ℝ) ^ (n₂ + n₃) * tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ n₃ /
      ((n₂.factorial : ℝ) * n₃.factorial))
  rw [← mul_assoc] at hs
  simp only [← neg_mul] at hs ⊢
  refine hs.congr_fun fun n₁ ↦ ?_
  rw [tsDensitySeriesTerm_def, tsDensityCoeffOne_def, tsDensityCoeffOne_def,
    tsDensityCoeffTwo_def, tsDensityCoeffTwo_def,
    show (-1 : ℝ) ^ (n₁ + n₂ + n₃) = (-1 : ℝ) ^ (n₂ + n₃) * (-1 : ℝ) ^ n₁ by
      rw [← pow_add]; congr 1; ring]
  simp only [Nat.cast_one, mul_one, neg_mul]
  ring

/-- Inner $n_1$-summation for fixed $(n_2, n_3) \in \mathbb{N}^2$ in **Proposition 3.4**: under
`IsNonResonantBetaPair βPos βNeg`, summing
`tsDensitySeriesTerm` over `n₁ : ℕ` yields the closed-form Laplace–Kummer integral term
(vanishing for $n_2 = 0$, matching `tsDensityCoeffOne_n3_zero` for $n_3 = 0$, and applying
`Complex.kummerU_ofReal_eq_kummerM_add` for $n_2, n_3 \ge 1$). -/
theorem hasSum_tsDensity_inner_n1 {αPos βPos αNeg βNeg ubarLam x : ℝ}
    (hnr : IsNonResonantBetaPair βPos βNeg) (hubar : 0 < ubarLam) (hx : 0 < x)
    (n₂ n₃ : ℕ) :
    HasSum (fun n₁ : ℕ ↦ tsDensitySeriesTerm αPos βPos αNeg βNeg ubarLam n₁ n₂ n₃ x)
      (((-1 : ℝ) ^ (n₂ + n₃) * tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ n₃ /
          ((n₂.factorial : ℝ) * n₃.factorial)) *
        (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * n₃)) := by
  obtain ⟨⟨hβPos0, _⟩, ⟨hβNeg0, _⟩, hnr_eq⟩ := isNonResonantBetaPair_iff.mp hnr
  rcases eq_or_ne n₂ 0 with rfl | hn₂_ne
  · have hzero : ∀ n₁ : ℕ, tsDensitySeriesTerm αPos βPos αNeg βNeg ubarLam n₁ 0 n₃ x = 0 :=
      fun n₁ ↦ by simp [tsDensitySeriesTerm_def, tsDensityCoeffOne_def, tsDensityCoeffTwo_def]
    simp_rw [hzero]
    simp only [Nat.cast_zero, mul_zero, Real.Gamma_zero, zero_mul, div_zero]
    exact hasSum_zero
  have hn₂ : 1 ≤ n₂ := Nat.one_le_iff_ne_zero.mpr hn₂_ne
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · have hsingle : ∀ n₁ : ℕ, n₁ ≠ 0 →
        tsDensitySeriesTerm αPos βPos αNeg βNeg ubarLam n₁ n₂ 0 x = 0 := fun n₁ hn₁ ↦ by
      have hc1 := (tsDensityCoeffOne_n3_zero (βNeg := βNeg) (ubarLam := ubarLam)
        (x := x) hβPos0 n₂).1 n₁ (Nat.one_le_iff_ne_zero.mpr hn₁)
      simp [tsDensitySeriesTerm_def, tsDensityCoeffTwo_def, hc1]
    have h0 : tsDensitySeriesTerm αPos βPos αNeg βNeg ubarLam 0 n₂ 0 x =
        ((-1 : ℝ) ^ (n₂ + 0) * tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ 0 /
            ((n₂.factorial : ℝ) * (0 : ℕ).factorial)) *
          (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * (0 : ℕ)) := by
      have hint : ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * (0 : ℕ)) =
          x ^ (-(1 + βPos * n₂)) * Real.Gamma (1 + βPos * n₂) := by
        have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 + βPos * n₂) (by positivity) hx
        have hcongr : (∫ u in Set.Ioi (0 : ℝ),
              Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * (0 : ℕ))) =
            ∫ u in Set.Ioi (0 : ℝ), u ^ (1 + βPos * n₂ - 1) * Real.exp (-(x * u)) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
            simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, add_sub_cancel_left]
            rw [mul_comm, neg_mul]
        rw [hcongr, h1, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
      have hc1_0 := (tsDensityCoeffOne_n3_zero (βNeg := βNeg) (ubarLam := ubarLam)
        (x := x) hβPos0 n₂).2
      have hG1_ne : Real.Gamma (1 + βPos * n₂) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      rw [hint, tsDensitySeriesTerm_def, tsDensityCoeffTwo_def, hc1_0]
      simp only [Nat.cast_zero, mul_zero, Real.Gamma_zero, div_zero, zero_mul, add_zero,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add]
      rw [show (-1 - βPos * (n₂ : ℝ)) = -(1 + βPos * n₂) by ring]
      field_simp [hG1_ne]
    rw [← h0]; exact hasSum_single 0 hsingle
  · exact hasSum_tsDensity_inner_n1_pos hβPos0 hβNeg0 hubar hx hn₂
      (Nat.one_le_iff_ne_zero.mpr hn₃_ne) (hnr_eq n₂ n₃ (by omega))

private lemma summable_abs_tsPlusDensity_series {a β x : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) :
    Summable fun k : ℕ ↦
      |(-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β)))| := by
  let C : ℝ := Real.pi⁻¹ * x⁻¹
  have hsum_maj : Summable fun n : ℕ ↦
      C * (((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * (a / x ^ β) ^ n) :=
    ((summable_floor_mul_factorial_div_factorial_mul_pow (R := a / x ^ β) hβ0.le hβ1
      (by positivity) 0).congr fun _ ↦ by simp only [pow_zero, mul_one]).mul_left C
  refine (hsum_maj.comp_injective Nat.succ_injective).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun k ↦ ?_
  dsimp only [Function.comp_apply]
  let n : ℕ := k + 1
  have hGinv : |(Real.Gamma (-((n : ℝ) * β)))⁻¹| ≤
      Real.pi⁻¹ * ((Nat.floor (β * n) + 1).factorial : ℝ) := by
    refine (abs_inv_Gamma_neg_le (mul_pos (by positivity) hβ0)).trans ?_
    gcongr; rw [mul_comm (n : ℝ) β]
    exact Gamma_le_factorial_of_Icc (by linarith [mul_nonneg hβ0.le (Nat.cast_nonneg n)]) le_rfl
  have hpow : |(-a) ^ n * x ^ (-((n : ℝ) * β) - 1)| = x⁻¹ * (a / x ^ β) ^ n := by
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos ha, abs_of_pos (Real.rpow_pos_of_pos hx _),
      show -((n : ℝ) * β) - 1 = -1 + -(β * (n : ℝ)) by ring, Real.rpow_add hx,
      Real.rpow_neg_one, Real.rpow_neg hx.le, Real.rpow_mul hx.le, Real.rpow_natCast,
      ← inv_pow, div_pow]
    ring
  rw [abs_div, hpow, abs_mul, abs_of_pos (Nat.cast_pos.mpr n.factorial_pos), div_eq_mul_inv,
    mul_inv, ← abs_inv]
  calc x⁻¹ * (a / x ^ β) ^ n * ((n.factorial : ℝ)⁻¹ * |(Real.Gamma (-((n : ℝ) * β)))⁻¹|)
      ≤ x⁻¹ * (a / x ^ β) ^ n *
          ((n.factorial : ℝ)⁻¹ * (Real.pi⁻¹ * ((Nat.floor (β * n) + 1).factorial : ℝ))) := by
        gcongr
    _ = C * (((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * (a / x ^ β) ^ n) := by
        dsimp [C]; ring

private lemma tsDensity_integral_laplace_step {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hx : 0 < x) :
    HasSum (fun n₂ : ℕ ↦
        ((-1 : ℝ) ^ n₂ * tsScalePos αPos βPos ^ n₂ / (n₂.factorial : ℝ)) *
          (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-x * u) * u ^ (βPos * n₂) *
              Real.exp (-tsScaleNeg αNeg βNeg * (tsLamSum lamPos lamNeg + u) ^ βNeg))
      (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
  let haPos := tsScalePos_pos hαPos hβPos0 hβPos1
  let haNeg := tsScaleNeg_pos hαNeg hβNeg0 hβNeg1
  let g : ℝ → ℝ := fun y ↦
    Real.exp (-lamPos * y - tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) *
      tsPlusDensity αNeg βNeg lamNeg y
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
    mul_nonneg (Real.exp_nonneg _) (tsPlusDensity_nonneg hαNeg hβNeg0.le hβNeg1 hlamNeg y)
  have hg_meas : Measurable g :=
    (Real.continuous_exp.comp (by fun_prop)).measurable.mul
      (measurable_tsPlusDensity αNeg βNeg lamNeg)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine (integrable_tsPlusDensity hαNeg hβNeg0.le hβNeg1 hlamNeg).integrableOn.mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_of_nonneg (hg_nn y)]
    exact mul_le_of_le_one_left (tsPlusDensity_nonneg hαNeg hβNeg0.le hβNeg1 hlamNeg y)
      (Real.exp_le_one_iff.mpr (by
        nlinarith [mul_nonneg haNeg.le (Real.rpow_nonneg hlamNeg.le βNeg), mul_pos hlamPos hy]))
  have hg_lap : ∀ {u : ℝ}, 0 ≤ u →
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-u * y) * g y =
        Real.exp (-tsScaleNeg αNeg βNeg * (tsLamSum lamPos lamNeg + u) ^ βNeg) := fun {u} hu ↦ by
    have hcongr : (fun y : ℝ ↦ Real.exp (-u * y) * g y) =
        fun y : ℝ ↦ Real.exp (-tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) *
          (Real.exp (-((u + lamPos) * y)) * tsPlusDensity αNeg βNeg lamNeg y) := by
      ext y; dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]
      conv_rhs => rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hcongr, integral_const_mul,
      integral_Ioi_exp_neg_mul_tsPlusDensity hαNeg hβNeg0 hβNeg1 hlamNeg (q := u + lamPos)
        (by linarith), ← Real.exp_add]
    congr 1; rw [tsScaleNeg_def, tsLamSum_def,
      show lamNeg + (u + lamPos) = lamPos + lamNeg + u by ring]; ring
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let c : ℕ → ℝ := fun k ↦
    (-tsScalePos αPos βPos) ^ (k + 1) /
      (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * βPos)))
  let F : ℕ → ℝ → ℝ := fun k y ↦ c k * (x + y) ^ (-(((k + 1 : ℕ) : ℝ) * βPos) - 1) * g y
  let bound : ℕ → ℝ → ℝ := fun k y ↦ |c k * x ^ (-(((k + 1 : ℕ) : ℝ) * βPos) - 1)| * g y
  have hle : ∀ k : ℕ, ∀ᵐ y ∂μ, ‖F k y‖ ≤ bound k y := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hrpow := Real.rpow_le_rpow_of_nonpos (z := -(((k + 1 : ℕ) : ℝ) * βPos) - 1)
      hx (by linarith : x ≤ x + y) (by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) hβPos0.le])
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (hg_nn y), abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)) (hg_nn y)
  have hsum_c : Summable fun k : ℕ ↦ |c k * x ^ (-(((k + 1 : ℕ) : ℝ) * βPos) - 1)| :=
    (summable_abs_tsPlusDensity_series haPos hβPos0 hβPos1 hx).congr fun k ↦ by
      dsimp only [c]; rw [div_mul_eq_mul_div]
  have hbound_int : Integrable (fun y ↦ ∑' k : ℕ, bound k y) μ := by
    simp_rw [show ∀ y, (∑' k : ℕ, bound k y) =
        (∑' k : ℕ, |c k * x ^ (-(((k + 1 : ℕ) : ℝ) * βPos) - 1)|) * g y from
      fun y ↦ tsum_mul_right]
    exact hg_int.const_mul _
  have hlim : ∀ᵐ y ∂μ, HasSum (fun k : ℕ ↦ F k y)
      (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        (tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hhs := (hasSum_tsPlusDensity_series (x := x + y)
        hαPos hβPos0 hβPos1 hlamPos (by linarith)).mul_left
      (Real.exp (lamPos * x - tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) *
        Real.exp (-(lamPos * (x + y)) + tsScalePos αPos βPos * lamPos ^ βPos) *
        tsPlusDensity αNeg βNeg lamNeg y)
    rw [tsOneSidedScale_def, ← tsScalePos_def] at hhs
    have hexp1 : Real.exp (lamPos * x - tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) *
          Real.exp (-(lamPos * (x + y)) + tsScalePos αPos βPos * lamPos ^ βPos) *
          Real.exp (lamPos * (x + y) - tsScalePos αPos βPos * lamPos ^ βPos) =
        Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_g : Real.exp (lamPos * x - tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) *
          Real.exp (-(lamPos * (x + y)) + tsScalePos αPos βPos * lamPos ^ βPos) =
        Real.exp (-lamPos * y - tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) := by
      rw [← Real.exp_add]; congr 1; rw [tsGammaParam_def]; ring
    rw [show Real.exp (lamPos * x - tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) *
          Real.exp (-(lamPos * (x + y)) + tsScalePos αPos βPos * lamPos ^ βPos) *
          tsPlusDensity αNeg βNeg lamNeg y *
          (Real.exp (lamPos * (x + y) - tsScalePos αPos βPos * lamPos ^ βPos) *
            tsPlusDensity αPos βPos lamPos (x + y)) =
        Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
          (tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y) by
      calc _ = (Real.exp (lamPos * x - tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) *
                Real.exp (-(lamPos * (x + y)) + tsScalePos αPos βPos * lamPos ^ βPos) *
                Real.exp (lamPos * (x + y) - tsScalePos αPos βPos * lamPos ^ βPos)) *
              (tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y) := by
                ring
        _ = _ := by rw [hexp1]] at hhs
    refine hhs.congr_fun fun k ↦ ?_
    dsimp only [F, c, g]
    rw [← hexp_g]; ring
  have hint_sum := hasSum_integral_of_dominated_convergence bound
    (fun k ↦ ((by fun_prop : Measurable fun y : ℝ ↦
      c k * (x + y) ^ (-(((k + 1 : ℕ) : ℝ) * βPos) - 1)).mul hg_meas).aestronglyMeasurable)
    hle (ae_of_all _ fun y ↦ hsum_c.mul_right (g y)) hbound_int hlim
  rw [integral_const_mul, ← tsDensity_eq_integral_Ioi hαPos hβPos0.le hβPos1 hlamPos
    hαNeg hβNeg0.le hβNeg1 hlamNeg x] at hint_sum
  have hg_pos : Integrable (Set.indicator (Set.Ioi 0) g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg_int
  have hterm_lap : ∀ k : ℕ, (∫ y in Set.Ioi (0 : ℝ), F k y) =
      ((-1 : ℝ) ^ (k + 1) * tsScalePos αPos βPos ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (1 / (Real.Gamma (-βPos * ((k + 1 : ℕ) : ℝ)) *
          Real.Gamma (1 + βPos * ((k + 1 : ℕ) : ℝ)))) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x * u) * u ^ (βPos * ((k + 1 : ℕ) : ℝ)) *
            Real.exp (-tsScaleNeg αNeg βNeg * (tsLamSum lamPos lamNeg + u) ^ βNeg) := fun k ↦ by
    let p : ℝ := βPos * ((k + 1 : ℕ) : ℝ)
    let h : ℝ → ℝ := fun z ↦ Set.indicator (Set.Ioi 0) g (z - x)
    have hp_pos : 0 < p := mul_pos hβPos0 (by positivity)
    have hh_meas : Measurable h := (hg_meas.indicator measurableSet_Ioi).comp
      (measurable_id.sub measurable_const)
    have hh_int : IntegrableOn (fun z : ℝ ↦ z ^ (-(p + 1)) * h z) (Set.Ioi 0) := by
      refine ((hg_pos.comp_sub_right x).const_mul (x ^ (-(p + 1)))).integrableOn.mono'
        (((by fun_prop : Measurable fun z : ℝ ↦ z ^ (-(p + 1))).mul hh_meas).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      by_cases hzx : 0 < z - x
      · have hpos : 0 ≤ h z := Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ z) _) hpos)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)) hpos
      · simp [h, hzx]
    have hshift_lhs :
        (∫ y in Set.Ioi (0 : ℝ), (x + y) ^ (-(p + 1)) * g y) =
          ∫ z in Set.Ioi (0 : ℝ), z ^ (-(p + 1)) * h z := by
      have h1 : (∫ y in Set.Ioi (0 : ℝ), (x + y) ^ (-(p + 1)) * g y) =
          ∫ y : ℝ, (x + y) ^ (-(p + 1)) * Set.indicator (Set.Ioi 0) g y := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Set.Ioi (0 : ℝ) <;> simp [hy]
      have h2 : (∫ z in Set.Ioi (0 : ℝ), z ^ (-(p + 1)) * h z) =
          ∫ z : ℝ, z ^ (-(p + 1)) * h z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          have hzx : z - x ∉ Set.Ioi (0 : ℝ) := by
            simp only [Set.mem_Ioi]; linarith [Set.notMem_Ioi.mp hz]
          simp [h, hzx]
      rw [h1, h2, ← integral_add_right_eq_self (fun z ↦ z ^ (-(p + 1)) * h z) x]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [h]; rw [add_sub_cancel_right, add_comm y x]
    have hshift_rhs : ∀ {u : ℝ}, 0 < u → (∫ z in Set.Ioi (0 : ℝ), Real.exp (-(z * u)) * h z) =
        Real.exp (-x * u) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-u * y) * g y := fun {u} _ ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
          have hzx : z - x ∉ Set.Ioi (0 : ℝ) := by
            simp only [Set.mem_Ioi]; linarith [Set.notMem_Ioi.mp hz]
          simp [h, hzx]),
        ← integral_add_right_eq_self (fun z ↦ Real.exp (-(z * u)) * h z) x,
        ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [h]; rw [add_sub_cancel_right]
      by_cases hy : y ∈ Set.Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hy]; dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add]
        conv_rhs => rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      · simp [hy]
    have htau := TauCeti.integral_Ioi_rpow_neg_smul (α := p) (by linarith : -1 < p) (g := h)
      (by simpa [smul_eq_mul] using hh_int)
    simp only [smul_eq_mul] at htau
    have hint_u : (∫ u in Set.Ioi (0 : ℝ),
          u ^ p * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-(z * u)) * h z) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * u) * u ^ p *
          Real.exp (-tsScaleNeg αNeg βNeg * (tsLamSum lamPos lamNeg + u) ^ βNeg) :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [hshift_rhs hu, hg_lap hu.le]; ring
    dsimp only [F]
    rw [show (∫ y in Set.Ioi (0 : ℝ), c k * (x + y) ^ (-(((k + 1 : ℕ) : ℝ) * βPos) - 1) * g y) =
        c k * ∫ y in Set.Ioi (0 : ℝ), (x + y) ^ (-(p + 1)) * g y by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      dsimp [p]; rw [show -(((k + 1 : ℕ) : ℝ) * βPos) - 1 = -(βPos * ((k + 1 : ℕ) : ℝ) + 1) by
        ring]; ring,
      hshift_lhs, htau, hint_u]
    have hpow_a : (-tsScalePos αPos βPos) ^ (k + 1) =
        (-1 : ℝ) ^ (k + 1) * tsScalePos αPos βPos ^ (k + 1) := by rw [← mul_pow, neg_one_mul]
    have hG_comm : Real.Gamma (-(((k + 1 : ℕ) : ℝ) * βPos)) = Real.Gamma (-p) := by
      dsimp [p]; rw [mul_comm]
    have hp_eq : βPos * ((k + 1 : ℕ) : ℝ) = p := rfl
    dsimp only [c]
    rw [neg_mul βPos ((k + 1 : ℕ) : ℝ), hpow_a, hG_comm, hp_eq, add_comm p 1]
    have hmul : ∀ A B C D J : ℝ, (A * B / (C * D)) * ((Real.Gamma (1 + p))⁻¹ * J) =
        (A * B / C) * (1 / (D * Real.Gamma (1 + p))) * J := fun A B C D J ↦ by ring
    exact hmul _ _ _ _ _
  have hint_sum' : HasSum (fun k : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), F k y)
      (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) :=
    hint_sum.congr_fun fun _ ↦ rfl
  simp_rw [hterm_lap] at hint_sum'
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.range_one, Real.Gamma_zero] using hint_sum'

/-- Double-sum convergence over $(n_2, n_3) \in \mathbb{N}^2$ of the $n_1$-resummed
Laplace–Kummer integral terms for `tsDensity` at $x > 0$ (without requiring non-resonance). -/
theorem hasSum_tsDensity_n2_n3_integral_term {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hx : 0 < x) :
    let I : ℕ × ℕ → ℝ := fun p ↦
      ((-1 : ℝ) ^ (p.1 + p.2) * tsScalePos αPos βPos ^ p.1 * tsScaleNeg αNeg βNeg ^ p.2 /
          ((p.1.factorial : ℝ) * p.2.factorial)) *
        (1 / (Real.Gamma (-βPos * p.1) * Real.Gamma (1 + βPos * p.1))) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x * u) * u ^ (βPos * p.1) * (tsLamSum lamPos lamNeg + u) ^ (βNeg * p.2)
    Summable I ∧
      HasSum I (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
  intro I
  let aPos : ℝ := tsScalePos αPos βPos
  let aNeg : ℝ := tsScaleNeg αNeg βNeg
  let ubarLam : ℝ := tsLamSum lamPos lamNeg
  have haPos : 0 < aPos := tsScalePos_pos hαPos hβPos0 hβPos1
  have haNeg : 0 < aNeg := tsScaleNeg_pos hαNeg hβNeg0 hβNeg1
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  obtain ⟨C₁, _, hbd₁⟩ := rpow_le_lin_add_const hβPos0 hβPos1 (by positivity : 0 < x / (3 * aPos))
  obtain ⟨C₂, _, hbd₂⟩ := rpow_le_lin_add_const hβNeg0 hβNeg1 (by positivity : 0 < x / (3 * aNeg))
  let j : ℕ × ℕ → ℝ → ℝ := fun p u ↦
    Real.pi⁻¹ * (aPos ^ p.1 / (p.1.factorial : ℝ)) * (aNeg ^ p.2 / (p.2.factorial : ℝ)) *
      Real.exp (-x * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2)
  let jtot : ℝ → ℝ := fun u ↦
    Real.pi⁻¹ * Real.exp (-x * u) * Real.exp (aPos * u ^ βPos) *
      Real.exp (aNeg * (ubarLam + u) ^ βNeg)
  have htot_int : Integrable jtot μ := by
    have hexp1 : ∀ u ≥ 0, Real.exp (aPos * u ^ βPos) ≤
        Real.exp (aPos * C₁) * Real.exp (x / 3 * u) := fun u hu ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left (hbd₁ u hu) haPos.le
      have h2 : aPos * (x / (3 * aPos) * u + C₁) = x / 3 * u + aPos * C₁ := by
        field_simp [haPos.ne']
      linarith
    have hexp2 : ∀ u ≥ 0, Real.exp (-x * u) * Real.exp (aNeg * (ubarLam + u) ^ βNeg) ≤
        Real.exp (aNeg * ((x / (3 * aNeg)) * ubarLam + C₂)) * Real.exp (-(2 * x / 3 * u)) :=
      fun u hu ↦ by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left (hbd₂ (ubarLam + u) (by linarith)) haNeg.le
        have h2 : aNeg * (x / (3 * aNeg) * (ubarLam + u) + C₂) =
            x / 3 * ubarLam + x / 3 * u + aNeg * C₂ := by field_simp [haNeg.ne']
        have h3 : aNeg * (x / (3 * aNeg) * ubarLam + C₂) = x / 3 * ubarLam + aNeg * C₂ := by
          field_simp [haNeg.ne']
        linarith
    have hdom : Integrable (fun u : ℝ ↦
        Real.pi⁻¹ * Real.exp (aPos * C₁) *
          Real.exp (aNeg * ((x / (3 * aNeg)) * ubarLam + C₂)) * Real.exp (-(x / 3) * u)) μ :=
      (integrableOn_exp_mul_Ioi (a := -(x / 3)) (by linarith) 0).const_mul _
    refine hdom.mono' (by fun_prop : Measurable jtot).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (by dsimp [jtot]; positivity)]
    calc jtot u = Real.pi⁻¹ * Real.exp (aPos * u ^ βPos) *
            (Real.exp (-x * u) * Real.exp (aNeg * (ubarLam + u) ^ βNeg)) := by dsimp [jtot]; ring
      _ ≤ Real.pi⁻¹ * (Real.exp (aPos * C₁) * Real.exp (x / 3 * u)) *
            (Real.exp (aNeg * ((x / (3 * aNeg)) * ubarLam + C₂)) *
              Real.exp (-(2 * x / 3 * u))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hexp1 u hu.le) (by positivity))
            (hexp2 u hu.le) (by positivity) (by positivity)
      _ = _ := by
          rw [show Real.pi⁻¹ * (Real.exp (aPos * C₁) * Real.exp (x / 3 * u)) *
                (Real.exp (aNeg * ((x / (3 * aNeg)) * ubarLam + C₂)) *
                  Real.exp (-(2 * x / 3 * u))) =
                Real.pi⁻¹ * Real.exp (aPos * C₁) *
                  Real.exp (aNeg * ((x / (3 * aNeg)) * ubarLam + C₂)) *
                  (Real.exp (x / 3 * u) * Real.exp (-(2 * x / 3 * u))) by ring,
            ← Real.exp_add, show x / 3 * u + -(2 * x / 3 * u) = -(x / 3) * u by ring]
  have hj_nn : ∀ p, ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ j p u := fun p u (hu : 0 < u) ↦ by
    dsimp [j]; positivity
  have hsum_n3 : ∀ n₂ : ℕ,
      HasSum (fun n₃ : ℕ ↦ I (n₂, n₃))
        (((-1 : ℝ) ^ n₂ * aPos ^ n₂ / (n₂.factorial : ℝ)) *
          (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-x * u) * u ^ (βPos * n₂) * Real.exp (-aNeg * (ubarLam + u) ^ βNeg)) :=
    fun n₂ ↦ by
      rcases eq_or_ne n₂ 0 with rfl | hn₂
      · simp only [I, Nat.cast_zero, mul_zero, Real.Gamma_zero, zero_mul, div_zero]
        exact hasSum_zero
      · let F₃ : ℕ → ℝ → ℝ := fun n₃ u ↦
          ((-aNeg) ^ n₃ / (n₃.factorial : ℝ)) *
            (Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * n₃))
        let bound₃ : ℕ → ℝ → ℝ := fun n₃ u ↦
          (aNeg ^ n₃ / (n₃.factorial : ℝ)) *
            (Real.exp (-x * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * n₃))
        have hle₃ : ∀ n₃ : ℕ, ∀ᵐ u ∂μ, ‖F₃ n₃ u‖ ≤ bound₃ n₃ u := fun n₃ ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          dsimp only [F₃, bound₃]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos haNeg,
            abs_of_pos (Nat.cast_pos.mpr n₃.factorial_pos),
            abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
              (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg (by linarith) _))]
        have hsum_b₃ : ∀ᵐ u ∂μ, Summable fun n₃ : ℕ ↦ bound₃ n₃ u := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          refine ((Real.summable_pow_div_factorial (aNeg * (ubarLam + u) ^ βNeg)).mul_left
            (Real.exp (-x * u) * u ^ (βPos * n₂))).congr fun n₃ ↦ ?_
          dsimp only [bound₃]
          rw [mul_pow, ← Real.rpow_natCast ((ubarLam + u) ^ βNeg) n₃,
            ← Real.rpow_mul (by linarith)]; ring
        have hbound_int₃ : Integrable (fun u ↦ ∑' n₃ : ℕ, bound₃ n₃ u) μ := by
          have heq_b : ∀ u ∈ Set.Ioi (0 : ℝ), (∑' n₃ : ℕ, bound₃ n₃ u) =
              Real.exp (-x * u) * u ^ (βPos * n₂) * Real.exp (aNeg * (ubarLam + u) ^ βNeg) :=
            fun u (hu : 0 < u) ↦ by
              have hexp := (hasSum_pow_div_factorial_exp (aNeg * (ubarLam + u) ^ βNeg)).mul_left
                (Real.exp (-x * u) * u ^ (βPos * n₂))
              exact (hexp.congr_fun fun n₃ ↦ by
                dsimp only [bound₃]
                rw [mul_pow, ← Real.rpow_natCast ((ubarLam + u) ^ βNeg) n₃,
                  ← Real.rpow_mul (by linarith)]; ring).tsum_eq
          refine ((htot_int.const_mul (Real.pi * (n₂.factorial : ℝ) / aPos ^ n₂)).mono'
            (by fun_prop : Measurable fun u : ℝ ↦
              Real.exp (-x * u) * u ^ (βPos * n₂) * Real.exp (aNeg * (ubarLam + u) ^ βNeg)
              ).aestronglyMeasurable ?_).congr
            ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (heq_b u hu).symm)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          rw [Real.norm_of_nonneg (by positivity)]
          have hp1 : (aPos * u ^ βPos) ^ n₂ / (n₂.factorial : ℝ) ≤ Real.exp (aPos * u ^ βPos) :=
            ((hasSum_pow_div_factorial_exp _).summable.le_tsum n₂
              (fun _ _ ↦ by positivity)).trans_eq (hasSum_pow_div_factorial_exp _).tsum_eq
          rw [mul_pow, ← Real.rpow_natCast (u ^ βPos) n₂, ← Real.rpow_mul hu.le] at hp1
          calc Real.exp (-x * u) * u ^ (βPos * n₂) * Real.exp (aNeg * (ubarLam + u) ^ βNeg)
              = (Real.pi * (n₂.factorial : ℝ) / aPos ^ n₂) *
                  (Real.pi⁻¹ * Real.exp (-x * u) *
                    (aPos ^ n₂ * u ^ (βPos * n₂) / (n₂.factorial : ℝ)) *
                    Real.exp (aNeg * (ubarLam + u) ^ βNeg)) := by
                  field_simp [Real.pi_ne_zero, haPos.ne']
            _ ≤ (Real.pi * (n₂.factorial : ℝ) / aPos ^ n₂) * jtot u := by dsimp [jtot]; gcongr
        have hlim₃ : ∀ᵐ u ∂μ, HasSum (fun n₃ : ℕ ↦ F₃ n₃ u)
            (Real.exp (-x * u) * u ^ (βPos * n₂) * Real.exp (-aNeg * (ubarLam + u) ^ βNeg)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          refine ((hasSum_pow_div_factorial_exp (-aNeg * (ubarLam + u) ^ βNeg)).mul_left
            (Real.exp (-x * u) * u ^ (βPos * n₂))).congr_fun fun n₃ ↦ ?_
          dsimp only [F₃]; rw [mul_pow, ← Real.rpow_natCast ((ubarLam + u) ^ βNeg) n₃,
            ← Real.rpow_mul (by linarith)]; ring
        refine ((hasSum_integral_of_dominated_convergence bound₃
          (fun n₃ ↦ (by fun_prop : Measurable (F₃ n₃)).aestronglyMeasurable) hle₃ hsum_b₃
          hbound_int₃ hlim₃).mul_left (((-1 : ℝ) ^ n₂ * aPos ^ n₂ / (n₂.factorial : ℝ)) *
            (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))))).congr_fun fun n₃ ↦ ?_
        dsimp only [I, F₃, μ]
        rw [integral_const_mul, pow_add,
          show (-aNeg) ^ n₃ = (-1 : ℝ) ^ n₃ * aNeg ^ n₃ by rw [← mul_pow, neg_one_mul]]
        ring
  have hsum_abs_n23 : Summable fun p : ℕ × ℕ ↦ |I p| := by
    have hj_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∑' p : ℕ × ℕ, ENNReal.ofReal (j p u)) = ENNReal.ofReal (jtot u) :=
      fun u (hu : 0 < u) ↦ by
        have hf1 := hasSum_pow_div_factorial_exp (aPos * u ^ βPos)
        have hf2 := hasSum_pow_div_factorial_exp (aNeg * (ubarLam + u) ^ βNeg)
        have hprod := hf1.summable.mul_of_nonneg hf2.summable
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)
        have hhas : HasSum (fun p : ℕ × ℕ ↦ j p u) (jtot u) := by
          have hmul : HasSum (fun p : ℕ × ℕ ↦
              Real.pi⁻¹ * Real.exp (-x * u) *
                (((aPos * u ^ βPos) ^ p.1 / (p.1.factorial : ℝ)) *
                  ((aNeg * (ubarLam + u) ^ βNeg) ^ p.2 / (p.2.factorial : ℝ))))
              (Real.pi⁻¹ * Real.exp (-x * u) *
                (Real.exp (aPos * u ^ βPos) * Real.exp (aNeg * (ubarLam + u) ^ βNeg))) :=
            (hf1.mul hf2 hprod).mul_left (Real.pi⁻¹ * Real.exp (-x * u))
          rw [show Real.pi⁻¹ * Real.exp (-x * u) *
                (Real.exp (aPos * u ^ βPos) * Real.exp (aNeg * (ubarLam + u) ^ βNeg)) =
                jtot u by dsimp [jtot]; ring] at hmul
          refine hmul.congr_fun fun p ↦ ?_
          dsimp only [j]; rw [mul_pow, mul_pow,
            ← Real.rpow_natCast (u ^ βPos) p.1, ← Real.rpow_mul hu.le,
            ← Real.rpow_natCast ((ubarLam + u) ^ βNeg) p.2,
            ← Real.rpow_mul (by linarith)]; ring
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ hj_nn p u hu) hhas.summable, hhas.tsum_eq]
    have hltsum : (∑' p : ℕ × ℕ, ∫⁻ u, ENNReal.ofReal (j p u) ∂μ) < ⊤ := by
      rw [← MeasureTheory.lintegral_tsum
        (fun p ↦ (by fun_prop : Measurable (j p)).ennreal_ofReal.aemeasurable)]
      calc ∫⁻ u, ∑' p : ℕ × ℕ, ENNReal.ofReal (j p u) ∂μ
          = ∫⁻ u, ENNReal.ofReal (jtot u) ∂μ :=
            lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hj_eq u hu)
        _ < ⊤ := htot_int.lintegral_lt_top
    have hIJ : ∀ p : ℕ × ℕ, |I p| ≤ (∫⁻ u, ENNReal.ofReal (j p u) ∂μ).toReal := fun p ↦ by
      have hj_le_tot : ∀ u ∈ Set.Ioi (0 : ℝ), j p u ≤ jtot u := fun u (hu : 0 < u) ↦ by
        have hp1 : (aPos * u ^ βPos) ^ p.1 / (p.1.factorial : ℝ) ≤ Real.exp (aPos * u ^ βPos) :=
          ((hasSum_pow_div_factorial_exp _).summable.le_tsum p.1 (fun _ _ ↦ by positivity)).trans_eq
            (hasSum_pow_div_factorial_exp _).tsum_eq
        have hp2 : (aNeg * (ubarLam + u) ^ βNeg) ^ p.2 / (p.2.factorial : ℝ) ≤
            Real.exp (aNeg * (ubarLam + u) ^ βNeg) :=
          ((hasSum_pow_div_factorial_exp _).summable.le_tsum p.2 (fun _ _ ↦ by positivity)).trans_eq
            (hasSum_pow_div_factorial_exp _).tsum_eq
        calc j p u = Real.pi⁻¹ * Real.exp (-x * u) *
                ((aPos * u ^ βPos) ^ p.1 / (p.1.factorial : ℝ)) *
                ((aNeg * (ubarLam + u) ^ βNeg) ^ p.2 / (p.2.factorial : ℝ)) := by
              dsimp [j]; rw [mul_pow, mul_pow, ← Real.rpow_natCast (u ^ βPos) p.1,
                ← Real.rpow_mul hu.le, ← Real.rpow_natCast ((ubarLam + u) ^ βNeg) p.2,
                ← Real.rpow_mul (by linarith)]; ring
          _ ≤ Real.pi⁻¹ * Real.exp (-x * u) * Real.exp (aPos * u ^ βPos) *
                Real.exp (aNeg * (ubarLam + u) ^ βNeg) := by gcongr
          _ = jtot u := rfl
      have hjp_int : Integrable (j p) μ := by
        refine htot_int.mono' (by fun_prop : Measurable (j p)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_of_nonneg (hj_nn p u hu)]; exact hj_le_tot u hu
      have htoReal : (∫⁻ u, ENNReal.ofReal (j p u) ∂μ).toReal = ∫ u, j p u ∂μ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hjp_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hj_nn p u hu),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun u hu ↦ hj_nn p u hu)]
      have hint_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2) :=
        setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity
      have hG_bd : |1 / (Real.Gamma (-βPos * p.1) * Real.Gamma (1 + βPos * p.1))| ≤ Real.pi⁻¹ := by
        have h := abs_inv_Gamma_add_one_mul_Gamma_neg_le (βPos * p.1)
        rwa [one_div, mul_comm (Real.Gamma (-βPos * p.1)), neg_mul]
      have hjp_eq : (∫ u, j p u ∂μ) = Real.pi⁻¹ * (aPos ^ p.1 * aNeg ^ p.2 /
          ((p.1.factorial : ℝ) * p.2.factorial)) *
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-x * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2) := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          dsimp [j]; ring
      rw [htoReal, hjp_eq]; dsimp only [I]
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (pow_pos haPos _), abs_of_pos (pow_pos haNeg _), abs_mul,
        abs_of_pos (Nat.cast_pos.mpr p.1.factorial_pos),
        abs_of_pos (Nat.cast_pos.mpr p.2.factorial_pos), abs_of_nonneg hint_nn]
      calc (aPos ^ p.1 * aNeg ^ p.2 / ((p.1.factorial : ℝ) * p.2.factorial)) *
              |1 / (Real.Gamma (-βPos * p.1) * Real.Gamma (1 + βPos * p.1))| *
              ∫ u in Set.Ioi (0 : ℝ),
                Real.exp (-x * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2)
          ≤ (aPos ^ p.1 * aNeg ^ p.2 / ((p.1.factorial : ℝ) * p.2.factorial)) * Real.pi⁻¹ *
              ∫ u in Set.Ioi (0 : ℝ),
                Real.exp (-x * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2) := by gcongr
        _ = _ := by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hIJ (ENNReal.summable_toReal hltsum.ne)
  have hsum_I : Summable I := Summable.of_norm (by simpa [Real.norm_eq_abs] using hsum_abs_n23)
  have hlap := tsDensity_integral_laplace_step hαPos hβPos0 hβPos1 hlamPos
    hαNeg hβNeg0 hβNeg1 hlamNeg hx
  have hhas_n2 : HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, I (n₂, n₃))
      (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) :=
    hlap.congr_fun fun n₂ ↦ (hsum_n3 n₂).tsum_eq
  refine ⟨hsum_I, ?_⟩
  rw [← hhas_n2.tsum_eq, ← hsum_I.tsum_prod' fun n₂ ↦ (hsum_n3 n₂).summable]
  exact hsum_I.hasSum

/-- **Proposition 3.4**, iterated `HasSum` form:
under `IsNonResonantBetaPair βPos βNeg`, the iterated series $\sum_{n_2}\sum_{n_3}\sum_{n_1}$
of `tsDensitySeriesTerm` converges unconditionally in $(n_2, n_3)$ after summing $n_1$ to
$e^{-\gamma + \lambda_+ x} f_{\mathrm{TS}}(x)$ for every $x > 0$. -/
theorem hasSum_tsDensity_iterated_series {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hnr : IsNonResonantBetaPair βPos βNeg) (hx : 0 < x) :
    HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n₁ n₂ n₃ x)
      (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  obtain ⟨hsum, hhas⟩ := hasSum_tsDensity_n2_n3_integral_term hαPos hβPos0 hβPos1 hlamPos
    hαNeg hβNeg0 hβNeg1 hlamNeg hx
  refine (hhas.prod_fiberwise fun n₂ ↦ (hsum.prod_factor n₂).hasSum).congr_fun fun n₂ ↦ ?_
  exact tsum_congr fun n₃ ↦
    (hasSum_tsDensity_inner_n1 (αPos := αPos) (αNeg := αNeg) hnr hubar hx n₂ n₃).tsum_eq

/-- **Proposition 3.4** (`\label{prop:series_density_GTS}`, `\eqref{eq:serie-gts-density}`),
iterated `tsum` form under `IsNonResonantBetaPair βPos βNeg`. -/
theorem tsDensity_eq_tsum_iterated {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hnr : IsNonResonantBetaPair βPos βNeg) (hx : 0 < x) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n₁ n₂ n₃ x := by
  have htsum := (hasSum_tsDensity_iterated_series hαPos hlamPos hαNeg hlamNeg hnr hx).tsum_eq
  calc tsDensity αPos βPos lamPos αNeg βNeg lamNeg x
      = Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) *
          (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
            tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
        rw [← mul_assoc, ← Real.exp_add,
          show tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x +
            (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) = 0 by ring,
          Real.exp_zero, one_mul]
    _ = _ := by rw [← htsum]

end Papers.arxiv_2510_01211
