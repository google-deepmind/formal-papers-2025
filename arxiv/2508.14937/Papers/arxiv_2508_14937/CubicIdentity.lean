module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajrudin Fejzić, "Nontrivial Solutions to a
   Cubic Identity and the Factorization of $n^2+n+1$", arXiv:2508.14937 (v4),
   https://arxiv.org/abs/2508.14937v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Modified Cubic Identity and Reduction to $a^2 + ab + b^2 = n^2 + n + 1$

Formalization of Sections 1 and 2 (`\label{MCI}`, `\eqref{e1}`) of Hajrudin Fejzić,
*"Nontrivial Solutions to a Cubic Identity and the Factorization of $n^2+n+1$"*,
`arXiv:2508.14937v4`:

1. **Sums of powers and Nicomachus's identity**: `sigma n = ∑ j ∈ Icc 1 n, j`,
   `sigmaCube n = ∑ j ∈ Icc 1 n, j ^ 3`, `two_mul_sigma`, and `nicomachus_identity`.
2. **Modified cubic identity and trivial families**: `IsCubicIdentitySol k x n` for
   $\sigma^3(n) + x^3 - k^3 = (\sigma(n) + x - k)^2$, together with the trivial families
   $(x, x, n)$, $(n - 1, 2, n)$, and $(0, n + 1, n)$.
3. **Quadratic reduction**: equivalence with $x^2 + kx + k^2 = n(n + 1) + (x - k)$ for $x \ne k$,
   and via $k = a - 1$, $x = b + 1$ with $a^2 + ab + b^2 = n^2 + n + 1$ for $a \ne b + 2$,
   identifying nontrivial positive solutions in both coordinate systems.

## Main declarations

- `Papers.arxiv_2508_14937.sigma`, `Papers.arxiv_2508_14937.sigma_def`,
  `Papers.arxiv_2508_14937.sigmaCube`, `Papers.arxiv_2508_14937.sigmaCube_def`,
  `Papers.arxiv_2508_14937.nicomachus_identity`.
- `Papers.arxiv_2508_14937.IsCubicIdentitySol`,
  `Papers.arxiv_2508_14937.isCubicIdentitySol_iff_quad`,
  `Papers.arxiv_2508_14937.isCubicIdentitySol_sub_one_add_one_iff`.
- `Papers.arxiv_2508_14937.IsNontrivialPositiveSol`,
  `Papers.arxiv_2508_14937.IsNontrivialQuadSol`,
  `Papers.arxiv_2508_14937.isNontrivialPositiveSol_iff_quadSol`,
  `Papers.arxiv_2508_14937.isNontrivialQuadSol_iff_coord_ne`,
  `Papers.arxiv_2508_14937.isNontrivialPositiveSol_iff_coord_ne`,
  `Papers.arxiv_2508_14937.exists_nontrivialPositiveSol_iff_exists_nontrivialQuadSol`,
  `Papers.arxiv_2508_14937.nontrivialPositiveSol_nine`,
  `Papers.arxiv_2508_14937.nontrivialPositiveSol_twenty_two`.
- `Papers.arxiv_2508_14937.counterexample_omitted_trivial_sol`,
  `Papers.arxiv_2508_14937.counterexample_zero_corollary`.

## Source correspondence

- `mladen7.tex` lines 44–88 (`\label{MCI}`, `\eqref{e1}`):
  Nicomachus's identity, the modified cubic identity, trivial families, and the change of
  variables $k = a - 1$, $x = b + 1$ reducing to $a^2 + ab + b^2 = n^2 + n + 1$.

## Formalization Notes

- `mladen7.tex` lines 68, 85, and 174 list only $x \ne k$,
  $x \ne 2$, $k \ne n - 1$ (equivalently $a \ne b + 2$, $b \ne 1$, $a \ne n$), omitting the
  trivial solution $(k, x) = (0, n + 1)$ (equivalently $(a, b) = (1, n)$, used as trivial in
  the proof on line 211); witnessed at $n = 2$ by `counterexample_omitted_trivial_sol`.
- `mladen7.tex` lines 249–255 omit $n \ge 1$ in Corollary 1,
  which fails at $n = 0$ ($N = 1$); witnessed by `counterexample_zero_corollary`.
-/

public section

namespace Papers.arxiv_2508_14937

/-! ### Sums of powers and Nicomachus's identity -/

/-- The sum $\sigma(n) = \sum_{j=1}^n j$. -/
def sigma (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, (j : ℤ)

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (n : ℕ) : sigma n = ∑ j ∈ Finset.Icc 1 n, (j : ℤ) := by
  rw [sigma]

/-- Closed form $2\sigma(n) = n(n + 1)$. -/
theorem two_mul_sigma (n : ℕ) : 2 * sigma n = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp
    simp only [sigma] at ih ⊢
    rw [hIcc, Finset.sum_insert hnotmem]
    push_cast
    linarith

/-- The sum of cubes $\sigma^3(n) = \sum_{j=1}^n j^3$. -/
def sigmaCube (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, (j : ℤ) ^ 3

/-- Definitional unfolding of `sigmaCube`. -/
theorem sigmaCube_def (n : ℕ) : sigmaCube n = ∑ j ∈ Finset.Icc 1 n, (j : ℤ) ^ 3 := by
  rw [sigmaCube]

/-- Nicomachus's identity $\sigma^3(n) = (\sigma(n))^2$. -/
theorem nicomachus_identity (n : ℕ) : sigmaCube n = (sigma n) ^ 2 := by
  induction n with
  | zero => simp [sigma, sigmaCube]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp
    have hsig_succ : sigma (n + 1) = sigma n + ((n : ℤ) + 1) := by
      simp only [sigma]
      rw [hIcc, Finset.sum_insert hnotmem]
      push_cast
      ring
    have hcube_succ : sigmaCube (n + 1) = sigmaCube n + ((n : ℤ) + 1) ^ 3 := by
      simp only [sigmaCube]
      rw [hIcc, Finset.sum_insert hnotmem]
      push_cast
      ring
    rw [hcube_succ, hsig_succ, ih]
    have h2 := two_mul_sigma n
    linear_combination -((n : ℤ) + 1) * h2

/-! ### Modified cubic identity and quadratic reduction -/

/-- Predicate that $(k, x, n)$ satisfies the modified cubic identity
$\sigma^3(n) + x^3 - k^3 = (\sigma(n) + x - k)^2$. -/
@[expose] def IsCubicIdentitySol (k x : ℤ) (n : ℕ) : Prop :=
  sigmaCube n + x ^ 3 - k ^ 3 = (sigma n + x - k) ^ 2

/-- Definitional characterization of `IsCubicIdentitySol`. -/
lemma isCubicIdentitySol_def (k x : ℤ) (n : ℕ) :
    IsCubicIdentitySol k x n ↔ sigmaCube n + x ^ 3 - k ^ 3 = (sigma n + x - k) ^ 2 :=
  Iff.rfl

/-- Trivial diagonal solution $(x, x, n)$. -/
theorem trivial_sol_diag (x : ℤ) (n : ℕ) : IsCubicIdentitySol x x n := by
  simp [isCubicIdentitySol_def, nicomachus_identity]

/-- Trivial solution $(n - 1, 2, n)$. -/
theorem trivial_sol_sub_one_two (n : ℕ) : IsCubicIdentitySol ((n : ℤ) - 1) 2 n := by
  rw [isCubicIdentitySol_def, nicomachus_identity]
  have h2 := two_mul_sigma n
  linear_combination ((n : ℤ) - 3) * h2

/-- Trivial solution $(0, n + 1, n)$ corresponding to Nicomachus's identity at $n + 1$. -/
theorem trivial_sol_zero_succ (n : ℕ) : IsCubicIdentitySol 0 ((n : ℤ) + 1) n := by
  rw [isCubicIdentitySol_def, nicomachus_identity]
  have h2 := two_mul_sigma n
  linear_combination -((n : ℤ) + 1) * h2

/-- Algebraic reduction of the modified cubic identity: $(k, x, n)$ satisfies
$\sigma^3(n) + x^3 - k^3 = (\sigma(n) + x - k)^2$ if and only if $x = k$ or
$x^2 + kx + k^2 = n(n + 1) + (x - k)$. -/
theorem isCubicIdentitySol_iff_quad (k x : ℤ) (n : ℕ) :
    IsCubicIdentitySol k x n ↔
      x = k ∨ x ^ 2 + k * x + k ^ 2 = (n : ℤ) * (n + 1) + (x - k) := by
  rw [isCubicIdentitySol_def, nicomachus_identity]
  have h2 := two_mul_sigma n
  have hdiff :
      (sigma n ^ 2 + x ^ 3 - k ^ 3) - (sigma n + x - k) ^ 2 =
        (x - k) * ((x ^ 2 + k * x + k ^ 2) - ((n : ℤ) * (n + 1) + (x - k))) := by
    linear_combination -(x - k) * h2
  constructor
  · intro hsol
    have hprod : (x - k) * ((x ^ 2 + k * x + k ^ 2) - ((n : ℤ) * (n + 1) + (x - k))) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with h1 | h2'
    · left; linarith
    · right; linarith
  · rintro (rfl | hquad)
    · ring
    · have hprod : (x - k) * ((x ^ 2 + k * x + k ^ 2) - ((n : ℤ) * (n + 1) + (x - k))) = 0 := by
        rw [hquad, sub_self, mul_zero]
      linarith

/-- Change of variables $k = a - 1$, $x = b + 1$: $(a - 1, b + 1, n)$ satisfies the modified
cubic identity if and only if $a = b + 2$ or $a^2 + ab + b^2 = n^2 + n + 1$. -/
theorem isCubicIdentitySol_sub_one_add_one_iff (a b : ℤ) (n : ℕ) :
    IsCubicIdentitySol (a - 1) (b + 1) n ↔
      a = b + 2 ∨ a ^ 2 + a * b + b ^ 2 = (n : ℤ) ^ 2 + n + 1 := by
  rw [isCubicIdentitySol_iff_quad]
  have hx : (b + 1 = a - 1) ↔ a = b + 2 := by omega
  have hq :
      ((b + 1) ^ 2 + (a - 1) * (b + 1) + (a - 1) ^ 2 =
          (n : ℤ) * (n + 1) + ((b + 1) - (a - 1))) ↔
        a ^ 2 + a * b + b ^ 2 = (n : ℤ) ^ 2 + n + 1 := by
    constructor <;> intro h <;> linarith
  exact or_congr hx hq

/-! ### Nontrivial positive solutions and coordinate equivalence -/

/-- A nontrivial positive solution $(k, x)$ to the modified cubic identity at $n$:
$k \ge 0$ ($a = k + 1 > 0$), $x \ge 2$ ($b = x - 1 > 0$), excluding the trivial solutions
$x = k$, $(k, x) = (n - 1, 2)$, and $(k, x) = (0, n + 1)$. -/
@[expose] def IsNontrivialPositiveSol (k x : ℤ) (n : ℕ) : Prop :=
  IsCubicIdentitySol k x n ∧ 0 ≤ k ∧ 2 ≤ x ∧
    x ≠ k ∧ (k, x) ≠ ((n : ℤ) - 1, 2) ∧ (k, x) ≠ (0, (n : ℤ) + 1)

/-- Definitional unfolding of `IsNontrivialPositiveSol`. -/
theorem isNontrivialPositiveSol_def (k x : ℤ) (n : ℕ) :
    IsNontrivialPositiveSol k x n ↔
      IsCubicIdentitySol k x n ∧ 0 ≤ k ∧ 2 ≤ x ∧
        x ≠ k ∧ (k, x) ≠ ((n : ℤ) - 1, 2) ∧ (k, x) ≠ (0, (n : ℤ) + 1) := Iff.rfl

/-- A nontrivial positive representation $(a, b) \in \mathbb{Z}^2$ of
$a^2 + ab + b^2 = n^2 + n + 1$: $a > 0$, $b > 0$, excluding $a = b + 2$,
$(a, b) = (n, 1)$, and $(a, b) = (1, n)$. -/
@[expose] def IsNontrivialQuadSol (a b : ℤ) (n : ℕ) : Prop :=
  a ^ 2 + a * b + b ^ 2 = (n : ℤ) ^ 2 + n + 1 ∧ 0 < a ∧ 0 < b ∧
    a ≠ b + 2 ∧ (a, b) ≠ ((n : ℤ), 1) ∧ (a, b) ≠ (1, (n : ℤ))

/-- Definitional unfolding of `IsNontrivialQuadSol`. -/
theorem isNontrivialQuadSol_def (a b : ℤ) (n : ℕ) :
    IsNontrivialQuadSol a b n ↔
      a ^ 2 + a * b + b ^ 2 = (n : ℤ) ^ 2 + n + 1 ∧ 0 < a ∧ 0 < b ∧
        a ≠ b + 2 ∧ (a, b) ≠ ((n : ℤ), 1) ∧ (a, b) ≠ (1, (n : ℤ)) := Iff.rfl

/-- Equivalence between `IsNontrivialPositiveSol k x n` and
`IsNontrivialQuadSol (k + 1) (x - 1) n`. -/
theorem isNontrivialPositiveSol_iff_quadSol (k x : ℤ) (n : ℕ) :
    IsNontrivialPositiveSol k x n ↔ IsNontrivialQuadSol (k + 1) (x - 1) n := by
  have hsub : IsCubicIdentitySol ((k + 1) - 1) ((x - 1) + 1) n ↔ IsCubicIdentitySol k x n := by
    ring_nf
  rw [IsNontrivialPositiveSol, IsNontrivialQuadSol, ← hsub, isCubicIdentitySol_sub_one_add_one_iff]
  constructor
  · rintro ⟨hor, hk, hx, hxk, htriv1, htriv2⟩
    have hne : k + 1 ≠ (x - 1) + 2 := by omega
    refine ⟨hor.resolve_left hne, by omega, by omega, hne, ?_, ?_⟩
    · intro h
      apply htriv1
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      simp only at h1 h2
      ext <;> simp <;> omega
    · intro h
      apply htriv2
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      simp only at h1 h2
      ext <;> simp <;> omega
  · rintro ⟨hquad, ha, hb, hne, htriv1, htriv2⟩
    refine ⟨Or.inr hquad, by omega, by omega, by omega, ?_, ?_⟩
    · intro h
      apply htriv1
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      simp only at h1 h2
      ext <;> simp <;> omega
    · intro h
      apply htriv2
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      simp only at h1 h2
      ext <;> simp <;> omega

/-- Existence of a nontrivial positive solution $(k, x)$ to the modified cubic identity at $n$ is
equivalent to existence of a nontrivial positive representation $(a, b)$ of
$a^2 + ab + b^2 = n^2 + n + 1$. -/
theorem exists_nontrivialPositiveSol_iff_exists_nontrivialQuadSol (n : ℕ) :
    (∃ k x : ℤ, IsNontrivialPositiveSol k x n) ↔
      (∃ a b : ℤ, IsNontrivialQuadSol a b n) := by
  constructor
  · rintro ⟨k, x, h⟩
    exact ⟨k + 1, x - 1, (isNontrivialPositiveSol_iff_quadSol k x n).mp h⟩
  · rintro ⟨a, b, h⟩
    refine ⟨a - 1, b + 1, (isNontrivialPositiveSol_iff_quadSol (a - 1) (b + 1) n).mpr ?_⟩
    convert h using 2 <;> ring

/-- Coordinate-wise characterization of `IsNontrivialQuadSol`: for positive integers $(a, b)$
satisfying $a^2 + ab + b^2 = n^2 + n + 1$, the pair exclusions $(a, b) \ne (n, 1)$ and
$(a, b) \ne (1, n)$ are equivalent to $b \ne 1$, $a \ne n$, $a \ne 1$, and $b \ne n$. -/
theorem isNontrivialQuadSol_iff_coord_ne (a b : ℤ) (n : ℕ) :
    IsNontrivialQuadSol a b n ↔
      a ^ 2 + a * b + b ^ 2 = (n : ℤ) ^ 2 + n + 1 ∧ 0 < a ∧ 0 < b ∧
        a ≠ b + 2 ∧ b ≠ 1 ∧ a ≠ (n : ℤ) ∧ a ≠ 1 ∧ b ≠ (n : ℤ) := by
  rw [isNontrivialQuadSol_def]
  constructor
  · rintro ⟨hquad, ha, hb, hne, h1, h2⟩
    refine ⟨hquad, ha, hb, hne, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hfac : (a - (n : ℤ)) * (a + n + 1) = 0 := by linarith
      have han : a = (n : ℤ) := by
        rcases mul_eq_zero.mp hfac with h | h <;> linarith
      exact h1 (Prod.ext han rfl)
    · rintro rfl
      have hfac : (b - 1) * (b + (n : ℤ) + 1) = 0 := by linarith
      have hb1 : b = 1 := by
        rcases mul_eq_zero.mp hfac with h | h <;> linarith
      exact h1 (Prod.ext rfl hb1)
    · rintro rfl
      have hfac : (b - (n : ℤ)) * (b + n + 1) = 0 := by linarith
      have hbn : b = (n : ℤ) := by
        rcases mul_eq_zero.mp hfac with h | h <;> linarith
      exact h2 (Prod.ext rfl hbn)
    · rintro rfl
      have hfac : (a - 1) * (a + (n : ℤ) + 1) = 0 := by linarith
      have ha1 : a = 1 := by
        rcases mul_eq_zero.mp hfac with h | h <;> linarith
      exact h2 (Prod.ext ha1 rfl)
  · rintro ⟨hquad, ha, hb, hne, _, han, ha1, _⟩
    refine ⟨hquad, ha, hb, hne, ?_, ?_⟩
    · intro h
      exact han (congr_arg Prod.fst h)
    · intro h
      exact ha1 (congr_arg Prod.fst h)

/-- Coordinate-wise characterization of `IsNontrivialPositiveSol`, expressing the exclusions of
the trivial solutions $(n - 1, 2)$ and $(0, n + 1)$ as $x \ne 2$, $k \ne n - 1$, $k \ne 0$, and
$x \ne n + 1$. -/
theorem isNontrivialPositiveSol_iff_coord_ne (k x : ℤ) (n : ℕ) :
    IsNontrivialPositiveSol k x n ↔
      IsCubicIdentitySol k x n ∧ 0 ≤ k ∧ 2 ≤ x ∧ x ≠ k ∧
        x ≠ 2 ∧ k ≠ (n : ℤ) - 1 ∧ k ≠ 0 ∧ x ≠ (n : ℤ) + 1 := by
  constructor
  · intro h
    obtain ⟨hsol, hk, hx, hxk, _, _⟩ := (isNontrivialPositiveSol_def k x n).mp h
    have hq := (isNontrivialQuadSol_iff_coord_ne (k + 1) (x - 1) n).mp
      ((isNontrivialPositiveSol_iff_quadSol k x n).mp h)
    obtain ⟨_, _, _, _, hb1, han, ha1, hbn⟩ := hq
    exact ⟨hsol, hk, hx, hxk, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hsol, hk, hx, hxk, _, hkn, hk0, _⟩
    rw [isNontrivialPositiveSol_def]
    refine ⟨hsol, hk, hx, hxk, ?_, ?_⟩
    · intro h
      exact hkn (congr_arg Prod.fst h)
    · intro h
      exact hk0 (congr_arg Prod.fst h)

/-- Non-vacuity witness at $n = 9$: $(k, x) = (5, 6)$ is a nontrivial positive solution,
corresponding to $6^2 + 6 \cdot 5 + 5^2 = 91 = 9^2 + 9 + 1$. -/
theorem nontrivialPositiveSol_nine : IsNontrivialPositiveSol 5 6 9 := by
  rw [isNontrivialPositiveSol_iff_quadSol, isNontrivialQuadSol_def]
  decide

/-- Non-vacuity witness at $n = 22$: $(k, x) = (12, 14)$ is a nontrivial positive solution,
corresponding to $13^2 + 13 \cdot 13 + 13^2 = 507 = 3 \cdot 13^2 = 22^2 + 22 + 1$. -/
theorem nontrivialPositiveSol_twenty_two : IsNontrivialPositiveSol 12 14 22 := by
  rw [isNontrivialPositiveSol_iff_quadSol, isNontrivialQuadSol_def]
  decide

/-! ### Compiling counterexamples for source discrepancies -/

/-- Counterexample showing that omitting $(k, x) \ne (0, n + 1)$ (i.e. $(a, b) \ne (1, n)$)
allows $(k, x) = (0, 3)$ at $n = 2$, even though $N = 2^2 + 2 + 1 = 7$ is prime. -/
theorem counterexample_omitted_trivial_sol :
    IsCubicIdentitySol 0 3 2 ∧
      0 < (1 : ℤ) ∧ 0 < (2 : ℤ) ∧
      (1 : ℤ) ≠ 2 + 2 ∧ ((1 : ℤ), 2) ≠ (2, 1) ∧
      Nat.Prime (2 ^ 2 + 2 + 1) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simpa using trivial_sol_zero_succ 2

/-- Counterexample showing that Corollary 1 requires $1 \le n$: at $n = 0$, $N = 0^2 + 0 + 1 = 1$
is neither prime nor $3p$ for any prime $p$, yet no nontrivial positive solution exists. -/
theorem counterexample_zero_corollary :
    ¬ Nat.Prime (0 ^ 2 + 0 + 1) ∧
      (∀ p : ℕ, 0 ^ 2 + 0 + 1 ≠ 3 * p) ∧
      ¬ ∃ k x : ℤ, IsNontrivialPositiveSol k x 0 := by
  refine ⟨by decide, fun p ↦ by omega, ?_⟩
  rw [exists_nontrivialPositiveSol_iff_exists_nontrivialQuadSol]
  rintro ⟨a, b, hquad, ha, hb, _, _, _⟩
  simp only [Nat.cast_zero] at hquad
  nlinarith

end Papers.arxiv_2508_14937
