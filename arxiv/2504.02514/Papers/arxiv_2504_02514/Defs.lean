module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "The
   Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member
   of the $k$th Lucas sequence", arXiv:2504.02514, https://arxiv.org/abs/2504.02514. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BugeaudLaurent
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Discriminant
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.TwoAdic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField

/-!
# Diophantine Equation $L_n^{(k)} = |\mathrm{Disc}(g_k)|$: Setup and $r = 0$

This module formalizes the core Diophantine equation
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ for $k \ge 2$ and $n \ge 0$ on the canonical
$k$-generalized Fibonacci/Lucas and polynomial discriminant carriers in `PaperLib`, states and
proves the paper's Section 2--5 prerequisites (modulo-$2$ periodicity, $2$-adic congruences for
$L_n^{(k)}$, the $2$-adic valuation of $\Delta_k$, Matveev's lower bound for linear forms in
logarithms of positive integers, and Bugeaud--Laurent's $p$-adic two-logarithm bound for positive
integers), and resolves Section 6.3 ($r = 0$, i.e.\ $n \equiv 0 \pmod{k + 1}$).

## Main declarations

- `Papers.arxiv_2504_02514.IsMainSolution`: predicate `2 ≤ k ∧ L_n^{(k)} = |Disc(g_k)|`, with
  `isMainSolution_iff` and discriminant-identity corollaries.
- `Papers.arxiv_2504_02514.lemma_lucas_mod_two_periodic` and
  `Papers.arxiv_2504_02514.lemma_lucas_mod_two_periodic_mul`: single-period and multi-period
  periodicity of $\{L_n^{(k)}\}$ modulo~$2$ with period $k + 1$.
- `Papers.arxiv_2504_02514.lemma_twoAdic_r_eq_zero`, `lemma_twoAdic_r_eq_one`,
  `lemma_twoAdic_r_eq_two`, `lemma_twoAdic_r_ge_three`: four-case $2$-adic congruences for
  $L_{r + m(k+1)}^{(k)}$.
- `Papers.arxiv_2504_02514.lemma_disc_twoAdic`: exact $2$-adic valuation of $\Delta_k$.
- `Papers.arxiv_2504_02514.theorem_matveev_pos_int`: Matveev's lower bound for positive integer
  bases $\gamma_i > 1$ (via `PaperLib.Real.matveev_linearForm_log`).
- `Papers.arxiv_2504_02514.lemma_bugeaudLaurent_pos_int`: Bugeaud--Laurent's $p$-adic bound for
  positive integer bases with minimal order $g$ modulo $p$ (via
  `Rat.bugeaudLaurent_padicLogarithms`).
- `Papers.arxiv_2504_02514.no_solution_of_r_eq_zero`: nonexistence of solutions with
  $n \equiv 0 \pmod{k + 1}$.

## Source correspondence

Formalizes Sections 1--5 and Section 6.3 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`):
- Eq. `(6.1)`: `IsMainSolution`, `IsMainSolution.eq_kGenFibDiscrNum`.
- Lemma 2.1 (lines 117--120): `lemma_lucas_mod_two_periodic`, `lemma_lucas_mod_two_periodic_mul`.
- Lemma 3.1 (lines 172--197): `lemma_twoAdic_r_eq_zero`,
  `lemma_twoAdic_r_eq_one`, `lemma_twoAdic_r_eq_two`, `lemma_twoAdic_r_ge_three`.
- Lemma 4.1 (lines 275--286): `lemma_disc_twoAdic`.
- Theorem 5.1 (lines 293--300): `theorem_matveev_pos_int`.
- Lemma 5.1 (lines 304--320): `lemma_bugeaudLaurent_pos_int`.
- Section 6.3 (lines 501--510): `no_solution_of_r_eq_zero`.

## Formalization Notes

None in the sections covered by this module.
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-! ### Core Diophantine Equation -/

/-- A pair `(k, n) : ℕ × ℕ` is a solution to the main Diophantine equation
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $k \ge 2$ and $n \ge 0$. -/
def IsMainSolution (k n : ℕ) : Prop :=
  2 ≤ k ∧ Int.kGenLucas k (n : ℤ) = |(Polynomial.kGenFibCharPoly k).discr|

/-- Unfolding characterization of `IsMainSolution`. -/
@[simp]
theorem isMainSolution_iff (k n : ℕ) :
    IsMainSolution k n ↔
      2 ≤ k ∧ Int.kGenLucas k (n : ℤ) = |(Polynomial.kGenFibCharPoly k).discr| :=
  Iff.rfl

/-- Any solution satisfies $2 \le k$. -/
theorem IsMainSolution.two_le {k n : ℕ} (h : IsMainSolution k n) : 2 ≤ k :=
  h.1

/-- Any solution satisfies $L_n^{(k)} = \Delta_k = (2^{k+1} k^k - (k+1)^{k+1}) / (k-1)^2$. -/
theorem IsMainSolution.eq_kGenFibDiscrNum {k n : ℕ} (h : IsMainSolution k n) :
    Int.kGenLucas k (n : ℤ) = Int.kGenFibDiscrNum k := by
  rw [h.2, Polynomial.abs_discr_kGenFibCharPoly h.1]

/-- Cleared-denominator identity for any solution:
$(k - 1)^2 L_n^{(k)} = 2^{k+1} k^k - (k + 1)^{k+1}$. -/
theorem IsMainSolution.mul_sub_one_sq_eq {k n : ℕ} (h : IsMainSolution k n) :
    ((k : ℤ) - 1) ^ 2 * Int.kGenLucas k (n : ℤ) =
      (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := by
  rw [h.eq_kGenFibDiscrNum, Int.mul_kGenFibDiscrNum_eq h.1, Int.kGenFibDiscrRawNum_def]

/-- Real-valued equality $L_n^{(k)} = (2^{k+1} k^k - (k+1)^{k+1}) / (k-1)^2$ for any solution. -/
theorem IsMainSolution.cast_real_eq {k n : ℕ} (h : IsMainSolution k n) :
    (Int.kGenLucas k (n : ℤ) : ℝ) =
      ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k - ((k : ℝ) + 1) ^ (k + 1)) / ((k : ℝ) - 1) ^ 2 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h.1
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk1 : ((k : ℝ) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hk1_pos).ne'
  rw [eq_div_iff hk1, mul_comm]
  exact_mod_cast h.mul_sub_one_sq_eq

/-! ### Sections 2--4: Modulo-$2$ Periodicity and $2$-Adic Valuations -/

/-- Periodicity of $\{L_n^{(k)}\}_{n \in \mathbb{Z}}$ modulo $2$ with period $k + 1$ for every
$k \ge 2$. -/
theorem lemma_lucas_mod_two_periodic {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Int.kGenLucas k (n + ((k : ℤ) + 1)) ≡ Int.kGenLucas k n [ZMOD 2] :=
  Int.kGenLucas_modEq_two_add hk n

/-- Multi-period periodicity of $\{L_n^{(k)}\}_{n \in \mathbb{Z}}$ modulo $2$ with period $k + 1$.
-/
theorem lemma_lucas_mod_two_periodic_mul {k : ℕ} (hk : 2 ≤ k) (n m : ℤ) :
    Int.kGenLucas k (n + m * ((k : ℤ) + 1)) ≡ Int.kGenLucas k n [ZMOD 2] :=
  Int.kGenLucas_modEq_two_add_mul hk n m

/-- $2$-adic congruence for $L_{m(k+1)}^{(k)}$ when $r = 0$:
$L_n^{(k)} \equiv 2(-1)^m \pmod{2^{k-2}}$. -/
theorem lemma_twoAdic_r_eq_zero {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Int.kGenLucas k (m * (k + 1) : ℕ) ≡ 2 * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (k - 2)] :=
  Int.kGenLucas_modEq_of_r_eq_zero hk m

/-- $2$-adic congruence for $L_{1 + m(k+1)}^{(k)}$ when $r = 1$:
$L_n^{(k)} \equiv (4m + 1)(-1)^m \pmod{2^{k-1}}$. -/
theorem lemma_twoAdic_r_eq_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Int.kGenLucas k (1 + m * (k + 1) : ℕ) ≡
      (4 * (m : ℤ) + 1) * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (k - 1)] :=
  Int.kGenLucas_modEq_of_r_eq_one hk m

/-- $2$-adic congruence for $L_{2 + m(k+1)}^{(k)}$ when $r = 2$:
$L_n^{(k)} \equiv (4m^2 + 6m + 3)(-1)^m \pmod{2^k}$. -/
theorem lemma_twoAdic_r_eq_two {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Int.kGenLucas k (2 + m * (k + 1) : ℕ) ≡
      (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ k] :=
  Int.kGenLucas_modEq_of_r_eq_two hk m

/-- $2$-adic congruence for $L_{r + m(k+1)}^{(k)}$ when $3 \le r \le k$:
$L_n^{(k)} \equiv (-1)^m 2^{r-2} L(m, r) \pmod{2^{k + r - 2}}$. -/
theorem lemma_twoAdic_r_ge_three {k r : ℕ} (hk : 2 ≤ k) (hr3 : 3 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    Int.kGenLucas k (r + m * (k + 1) : ℕ) ≡
      (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * Int.kGenLucasCongFactor m r
        [ZMOD (2 : ℤ) ^ (k + r - 2)] :=
  Int.kGenLucas_modEq_of_three_le_r hk hr3 hrk m

/-- Exact $2$-adic valuation of $\Delta_k = \lvert\mathrm{Disc}(g_k)\rvert$: $0$ when $k$ is even
and $k - 1$ when $k$ is odd. -/
theorem lemma_disc_twoAdic {k : ℕ} (hk : 2 ≤ k) :
    padicValInt 2 (Int.kGenFibDiscrNum k) = if Even k then 0 else k - 1 :=
  Int.padicValInt_two_kGenFibDiscrNum hk

/-! ### Section 5: Matveev and Bugeaud--Laurent Specializations -/

/-- Matveev's lower bound for a nonvanishing multiplicative linear form
$\Gamma = \prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$ in positive integers $\gamma_i > 1$:
\[
  \log \lvert \Gamma \rvert
    > -1.4 \cdot 30^{t + 3} \cdot t^{4.5} (1 + \log B) \prod_{i=1}^t \log \gamma_i
\]
whenever $\lvert b_i \rvert \le B$ for all $i$. Derived from `PaperLib.Real.matveev_linearForm_log`
over $\mathbb{Q} \subseteq \mathbb{R}$. -/
theorem theorem_matveev_pos_int {t : ℕ} (γ : Fin t → ℕ) (b : Fin t → ℤ) (B : ℝ)
    (hγ : ∀ i : Fin t, 1 < γ i)
    (hΓ : (∏ i : Fin t, (γ i : ℝ) ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B) :
    -1.4 * (30 : ℝ) ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) *
        (∏ i : Fin t, Real.log (γ i : ℝ)) <
      Real.log |(∏ i : Fin t, (γ i : ℝ) ^ b i) - 1| := by
  let E : IntermediateField ℚ ℝ := ⊥
  let γE : Fin t → E := fun i ↦ (γ i : E)
  let A : Fin t → ℝ := fun i ↦ Real.log (γ i : ℝ)
  have hcoe : ∀ i : Fin t, (γE i : ℝ) = (γ i : ℝ) := fun i ↦ by
    change ((γ i : E) : ℝ) = (γ i : ℝ)
    exact map_natCast E.val (γ i)
  have hfin : Module.finrank ℚ E = 1 := IntermediateField.finrank_bot
  have hγ_pos : ∀ i : Fin t, 0 < (γE i : ℝ) := fun i ↦ by
    rw [hcoe i]
    exact Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (hγ i))
  have hΛ : Real.mulLinearFormSubOne b (fun i ↦ (γE i : ℝ)) ≠ 0 := by
    rw [Real.mulLinearFormSubOne_def]
    simpa only [hcoe] using hΓ
  have hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γE i : ℝ))
        (max |Real.log (γE i : ℝ)| 0.16) ≤ A i := by
    intro i
    rw [hfin, Nat.cast_one, one_mul, hcoe i, NumberField.absLogHeight₁_natCast]
    have hge2 : (2 : ℝ) ≤ (γ i : ℝ) := by exact_mod_cast hγ i
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_ge : Real.log 2 ≤ Real.log (γ i : ℝ) := Real.log_le_log zero_lt_two hge2
    have hlog_nn : 0 ≤ Real.log (γ i : ℝ) := by linarith
    rw [abs_of_nonneg hlog_nn]
    exact max_le le_rfl (max_le le_rfl (by linarith))
  have hsat := Real.satisfiesMatveevBound_of_ne_zero E hγ_pos hΛ hB hA
  rw [Real.satisfiesMatveevBound_iff, Real.matveevLowerBoundRHS_def,
    Real.mulLinearFormSubOne_def, hfin] at hsat
  simp only [hcoe, Nat.cast_one, one_pow, Real.log_one, add_zero, mul_one] at hsat
  linarith

/-- Bugeaud--Laurent explicit $p$-adic bound for positive integers $\alpha_1, \alpha_2 \ge 1$ that
are multiplicatively independent over $\mathbb{Q}$, where $g \ge 1$ is the smallest positive integer
satisfying $\alpha_1^g \equiv \alpha_2^g \equiv 1 \pmod p$:
\[
  v_p(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(p, g, A_1, A_2, b_1, b_2).
\]
Derived from `Rat.bugeaudLaurent_padicLogarithms` (for odd primes $p \ge 3$) and
`Int.bugeaudLaurent_twoAdic_g_one` (for $p = 2$, where minimality forces $g = 1$). -/
theorem lemma_bugeaudLaurent_pos_int {p g : ℕ} (hp : p.Prime)
    (α₁ α₂ b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hg : 1 ≤ g)
    (hg₁ : (p : ℤ) ∣ (α₁ : ℤ) ^ g - 1) (hg₂ : (p : ℤ) ∣ (α₂ : ℤ) ^ g - 1)
    (hg_min : ∀ g' : ℕ, 1 ≤ g' →
      (p : ℤ) ∣ (α₁ : ℤ) ^ g' - 1 → (p : ℤ) ∣ (α₂ : ℤ) ^ g' - 1 → g ≤ g')
    (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂)
    (hA₁ : max (Real.log (α₁ : ℝ)) (Real.log (p : ℝ)) ≤ Real.log A₁)
    (hA₂ : max (Real.log (α₂ : ℝ)) (Real.log (p : ℝ)) ≤ Real.log A₂) :
    (padicValInt p ((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂) : ℝ) ≤
      Real.bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hA₁_gt : 1 < A₁ := by
    have hlog_pos : 0 < Real.log A₁ := hlogp_pos.trans_le ((le_max_right _ _).trans hA₁)
    exact (Real.log_pos_iff hA₁_pos.le).mp hlog_pos
  have hA₂_gt : 1 < A₂ := by
    have hlog_pos : 0 < Real.log A₂ := hlogp_pos.trans_le ((le_max_right _ _).trans hA₂)
    exact (Real.log_pos_iff hA₂_pos.le).mp hlog_pos
  have hndvd : ∀ {a : ℕ}, (p : ℤ) ∣ (a : ℤ) ^ g - 1 → ¬ (p : ℤ) ∣ (a : ℤ) := by
    intro a hga hpa
    have hpow : (p : ℤ) ∣ (a : ℤ) ^ g := dvd_pow hpa (by omega)
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hpow hga
      simpa using this
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.not_dvd_one hp1
  have hndvd₁ : ¬ (p : ℤ) ∣ (α₁ : ℤ) := hndvd hg₁
  have hndvd₂ : ¬ (p : ℤ) ∣ (α₂ : ℤ) := hndvd hg₂
  have habs₁ : |((α₁ : ℤ) : ℝ)| = (α₁ : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) α₁)]
  have habs₂ : |((α₂ : ℤ) : ℝ)| = (α₂ : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) α₂)]
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · have hodd₁ : (2 : ℤ) ∣ (α₁ : ℤ) ^ 1 - 1 := by
      rw [pow_one]
      have : ¬ (2 : ℤ) ∣ (α₁ : ℤ) := hndvd₁
      omega
    have hodd₂ : (2 : ℤ) ∣ (α₂ : ℤ) ^ 1 - 1 := by
      rw [pow_one]
      have : ¬ (2 : ℤ) ∣ (α₂ : ℤ) := hndvd₂
      omega
    have hg_eq : g = 1 := le_antisymm (hg_min 1 le_rfl hodd₁ hodd₂) hg
    subst hg_eq
    have hA₁' : max (Real.log |((α₁ : ℤ) : ℝ)|) (Real.log 2) ≤ Real.log A₁ := by
      rw [habs₁]; simpa using hA₁
    have hA₂' : max (Real.log |((α₂ : ℤ) : ℝ)|) (Real.log 2) ≤ Real.log A₂ := by
      rw [habs₂]; simpa using hA₂
    exact Int.bugeaudLaurent_twoAdic_g_one (α₁ : ℤ) (α₂ : ℤ) b₁ b₂ A₁ A₂
      hndvd₁ hndvd₂ (by simpa using hindep) hb₁ hb₂ hA₁_gt hA₂_gt hA₁' hA₂'
  · have hv₁ : padicValRat p (α₁ : ℚ) = 0 := by
      rw [show (α₁ : ℚ) = ((α₁ : ℤ) : ℚ) by rfl, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hndvd₁, Nat.cast_zero]
    have hv₂ : padicValRat p (α₂ : ℚ) = 0 := by
      rw [show (α₂ : ℚ) = ((α₂ : ℤ) : ℚ) by rfl, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hndvd₂, Nat.cast_zero]
    have hord₁ : 1 ≤ padicValRat p ((α₁ : ℚ) ^ g - 1) := by
      have hne : (α₁ : ℤ) ^ g - 1 ≠ 0 := by
        intro h0
        apply hindep.pow_sub_one_ne_zero hg
        have : (((α₁ : ℤ) ^ g - 1 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
        simpa using this
      have heq : (α₁ : ℚ) ^ g - 1 = (((α₁ : ℤ) ^ g - 1 : ℤ) : ℚ) := by push_cast; rfl
      rw [heq, padicValRat.of_int]
      have hge : 1 ≤ padicValInt p ((α₁ : ℤ) ^ g - 1) := by
        have hd : ((p : ℤ) ^ 1) ∣ ((α₁ : ℤ) ^ g - 1) := by simpa using hg₁
        exact ((padicValInt_dvd_iff 1 _).mp hd).resolve_left hne
      exact_mod_cast hge
    have hord₂ : 1 ≤ padicValRat p ((α₂ : ℚ) ^ g - 1) := by
      have hne : (α₂ : ℤ) ^ g - 1 ≠ 0 := by
        intro h0
        apply hindep.pow_sub_one_ne_zero_right hg
        have : (((α₂ : ℤ) ^ g - 1 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
        simpa using this
      have heq : (α₂ : ℚ) ^ g - 1 = (((α₂ : ℤ) ^ g - 1 : ℤ) : ℚ) := by push_cast; rfl
      rw [heq, padicValRat.of_int]
      have hge : 1 ≤ padicValInt p ((α₂ : ℤ) ^ g - 1) := by
        have hd : ((p : ℤ) ^ 1) ∣ ((α₂ : ℤ) ^ g - 1) := by simpa using hg₂
        exact ((padicValInt_dvd_iff 1 _).mp hd).resolve_left hne
      exact_mod_cast hge
    have hord : Rat.HasBugeaudLaurentOrder p g (α₁ : ℚ) (α₂ : ℚ) :=
      (Rat.hasBugeaudLaurentOrder_iff p g (α₁ : ℚ) (α₂ : ℚ)).mpr
        ⟨hg, fun _ ↦ ⟨hord₁, hord₂⟩, fun h2 ↦ by omega⟩
    have hht₁ : Height.logHeight₁ (α₁ : ℚ) = Real.log (α₁ : ℝ) := by
      rw [show (α₁ : ℚ) = ((α₁ : ℤ) : ℚ) by rfl, Rat.logHeight₁_intCast, habs₁]
    have hht₂ : Height.logHeight₁ (α₂ : ℚ) = Real.log (α₂ : ℝ) := by
      rw [show (α₂ : ℚ) = ((α₂ : ℤ) : ℚ) by rfl, Rat.logHeight₁_intCast, habs₂]
    have hval_cast :
        (padicValInt p ((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂) : ℝ) =
          (padicValRat p ((α₁ : ℚ) ^ b₁ - (α₂ : ℚ) ^ b₂) : ℝ) := by
      have hq : (((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂ : ℤ) : ℚ) =
          (α₁ : ℚ) ^ b₁ - (α₂ : ℚ) ^ b₂ := by push_cast; rfl
      rw [← hq, padicValRat.of_int, Int.cast_natCast]
    rw [hval_cast]
    exact Rat.bugeaudLaurent_padicLogarithms hp (α₁ : ℚ) (α₂ : ℚ) b₁ b₂ A₁ A₂
      hv₁ hv₂ hindep hb₁ hb₂ hord hA₁_gt hA₂_gt (hht₁ ▸ hA₁) (hht₂ ▸ hA₂)

/-! ### Section 6.3: The Case $r = 0$ -/

private lemma kGenLucas_three_strictMono {n : ℕ} (hn : 2 ≤ n) :
    Int.kGenLucas 3 (n : ℤ) < Int.kGenLucas 3 ((n + 1 : ℕ) : ℤ) := by
  have hrec := Int.kGenLucas_eq_sum (k := 3) (by decide) ((n + 1 : ℕ) : ℤ)
  have hIcc : Finset.Icc (1 : ℤ) ((3 : ℕ) : ℤ) = {1, 2, 3} := by decide
  rw [hIcc] at hrec
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Int.reduceEq, or_self, not_false_eq_true] at hrec
  have h1 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
  have h2 : (((n + 1 : ℕ) : ℤ) - 2) = (n : ℤ) - 1 := by push_cast; ring
  have h3 : (((n + 1 : ℕ) : ℤ) - 3) = (n : ℤ) - 2 := by push_cast; ring
  rw [h1, h2, h3] at hrec
  have hpos1 : 0 < Int.kGenLucas 3 ((n : ℤ) - 1) := Int.kGenLucas_pos (by decide) (by omega)
  have hpos2 : 0 < Int.kGenLucas 3 ((n : ℤ) - 2) := Int.kGenLucas_pos (by decide) (by omega)
  linarith

private lemma kGenLucas_three_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Int.kGenLucas 3 (a : ℤ) ≤ Int.kGenLucas 3 (b : ℤ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hma ih =>
    exact ih.trans (kGenLucas_three_strictMono (ha.trans hma)).le

private lemma kGenLucas_three_values :
    Int.kGenLucas 3 0 = 2 ∧ Int.kGenLucas 3 1 = 1 ∧ Int.kGenLucas 3 2 = 3 ∧
      Int.kGenLucas 3 3 = 6 ∧ Int.kGenLucas 3 4 = 10 ∧ Int.kGenLucas 3 5 = 19 ∧
      Int.kGenLucas 3 6 = 35 ∧ Int.kGenLucas 3 7 = 64 := by
  have h0 : Int.kGenLucas 3 0 = 2 := Int.kGenLucas_zero (by decide)
  have h1 : Int.kGenLucas 3 1 = 1 := Int.kGenLucas_one (by decide)
  have h2 : Int.kGenLucas 3 2 = 3 := Int.kGenLucas_two (by decide)
  have h3 : Int.kGenLucas 3 3 = 6 := by
    have := Int.kGenLucas_eq_three_mul_two_pow (k := 3) (by decide) (n := 3) (by decide) le_rfl
    norm_num at this
    exact this
  have h4 : Int.kGenLucas 3 4 = 10 := by
    have := Int.kGenLucas_succ_self (k := 3) (by decide)
    norm_num at this
    exact this
  have h5 : Int.kGenLucas 3 5 = 19 := by
    have h := Int.kGenLucas_eq_two_mul_pred_sub (k := 3) (by decide) 5
    norm_num [h1, h4] at h
    exact h
  have h6 : Int.kGenLucas 3 6 = 35 := by
    have h := Int.kGenLucas_eq_two_mul_pred_sub (k := 3) (by decide) 6
    norm_num [h2, h5] at h
    exact h
  have h7 : Int.kGenLucas 3 7 = 64 := by
    have h := Int.kGenLucas_eq_two_mul_pred_sub (k := 3) (by decide) 7
    norm_num [h3, h6] at h
    exact h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- For $k = 3$, $\lvert\mathrm{Disc}(g_3)\rvert = 44$ does not belong to $\{L_n^{(3)}\}_{n \ge 0}$.
-/
theorem no_solution_k_eq_three {n : ℕ} (hsol : IsMainSolution 3 n) : False := by
  have heq : Int.kGenLucas 3 (n : ℤ) = 44 := by
    rw [hsol.eq_kGenFibDiscrNum, Int.kGenFibDiscrNum_three]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := kGenLucas_three_values
  by_cases hn7 : n < 7
  · interval_cases n <;> simp_all
  · have hle : Int.kGenLucas 3 ((7 : ℕ) : ℤ) ≤ Int.kGenLucas 3 (n : ℤ) :=
      kGenLucas_three_le_of_le (by decide) (by omega)
    norm_num at hle
    omega

/-- **Modular case $r = 0$**: There is no solution $(k, n)$ to $L_n^{(k)} =
\lvert\mathrm{Disc}(g_k)\rvert$ with $k \ge 2$, $n \ge 0$, and $n \equiv 0 \pmod{k + 1}$. -/
theorem no_solution_of_r_eq_zero {k n : ℕ} (hsol : IsMainSolution k n)
    (hr : n % (k + 1) = 0) : False := by
  have hk2 : 2 ≤ k := hsol.two_le
  have heven_L : Even (Int.kGenLucas k (n : ℤ)) := by
    rw [Int.even_kGenLucas_iff_mod hk2]
    left
    have hrZ : (n : ℤ) % ((k : ℤ) + 1) = 0 := by exact_mod_cast hr
    exact hrZ
  have heven_D : Even (Int.kGenFibDiscrNum k) := hsol.eq_kGenFibDiscrNum ▸ heven_L
  have hodd_k : ¬ Even k := by
    intro hk_even
    have hval0 : padicValInt 2 (Int.kGenFibDiscrNum k) = 0 := by
      simpa [hk_even] using Int.padicValInt_two_kGenFibDiscrNum hk2
    have hdvd : ((2 : ℤ) ^ 1) ∣ Int.kGenFibDiscrNum k := by
      rw [pow_one]
      exact even_iff_two_dvd.mp heven_D
    have hne : Int.kGenFibDiscrNum k ≠ 0 := (Int.kGenFibDiscrNum_pos hk2).ne'
    have hge1 : 1 ≤ padicValInt 2 (Int.kGenFibDiscrNum k) :=
      ((padicValInt_dvd_iff 1 _).mp hdvd).resolve_left hne
    omega
  by_cases hk3 : k = 3
  · subst hk3
    exact no_solution_k_eq_three hsol
  · have hk5 : 5 ≤ k := by
      rcases Nat.even_or_odd k with he | ⟨t, rfl⟩
      · exact False.elim (hodd_k he)
      · omega
    have hn_eq : n = (n / (k + 1)) * (k + 1) := by
      have hdm := Nat.div_add_mod n (k + 1)
      rw [hr, add_zero] at hdm
      linarith
    have hvL : padicValInt 2 (Int.kGenLucas k (n : ℤ)) = 1 := by
      rw [hn_eq]
      exact Int.padicValInt_kGenLucas_of_r_eq_zero (by omega) (n / (k + 1))
    have hvD : padicValInt 2 (Int.kGenFibDiscrNum k) = k - 1 := by
      simpa [hodd_k] using Int.padicValInt_two_kGenFibDiscrNum hk2
    rw [hsol.eq_kGenFibDiscrNum, hvD] at hvL
    omega

end Papers.arxiv_2504_02514
