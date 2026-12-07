module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "A note on solitary numbers",
   arXiv:2503.11694 (v2), https://arxiv.org/abs/2503.11694v2, DOI:
   https://doi.org/10.7546/nntdm.2025.31.3.617-623. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.FriendlyNumbers.Basic

/-!
# Abundancy Index Properties and Friends of Fourteen

Elementary multiplicative, product, monotonicity, and Euler-product upper-bound properties of the
abundancy index $I(n) = \sigma_1(n) / n$, together with the foundational characterization and lower
bound $F > 14$ for any friend $F$ of $14$, formalized under standard Lean axioms from Sagar
Mandal, *"A note on solitary numbers"* (`arXiv:2503.11694v2`).

## Main declarations

- **Abundancy index product and bound identities**:
  - `abundancyIndex_mul_of_coprime`: weak multiplicativity $I(n m) = I(n) I(m)$ for coprime
    $n, m \in \mathbb{N}$;
  - `abundancyIndex_lt_mul_left`: strict monotonicity $I(n) < I(\gamma n)$ for $\gamma > 1$ and
    $n > 0$;
  - `abundancyIndex_prod_prime_pow_eq_geom_sum`, `abundancyIndex_prod_prime_pow_eq_sub_div`, and
    `abundancyIndex_prod_prime_pow_eq`: geometric-sum and closed-form rational product formulas for
    $I\bigl(\prod_{i=0}^{k-1} p_i^{\gamma_i}\bigr)$ over pairwise distinct primes;
  - `abundancyIndex_prod_prime_pow_le_of_le`: prime-base antitonicity
    $I\bigl(\prod_{i=0}^{k-1} q_i^{\gamma_i}\bigr) \le
    I\bigl(\prod_{i=0}^{k-1} p_i^{\gamma_i}\bigr)$ for pairwise distinct primes with $p_i \le q_i$;
  - `abundancyIndex_prod_prime_pow_lt`: strict Euler-product ceiling
    $I\bigl(\prod_{i=0}^{k-1} p_i^{\gamma_i}\bigr) < \prod_{i=0}^{k-1} \frac{p_i}{p_i - 1}$ for
    $k > 0$.
- **Friends of $14$**:
  - `abundancyIndex_fourteen`: exact value $I(14) = 12 / 7$;
  - `IsFriendOfFourteen`, `isFriendOfFourteen_def`, `isFriendOfFourteen_iff`: predicate
    `Nat.AreFriends F 14` and its unfolding characterization;
  - `IsFriendOfFourteen.pos`, `IsFriendOfFourteen.ne_zero`, `IsFriendOfFourteen.ne_fourteen`,
    `IsFriendOfFourteen.abundancyIndex_eq`, `IsFriendOfFourteen.seven_mul_sigma_one_eq`:
    positivity, distinctness from $14$, abundancy equation, and $7 \sigma_1(F) = 12 F$;
  - `not_isFriendOfFourteen_of_le_fourteen`, `IsFriendOfFourteen.fourteen_lt`: exclusion of
    $F \le 14$ and strict lower bound $14 < F$.

## Source correspondence

- `main.tex` (`arXiv:2503.11694v2`):
  - `\label{Lemma 2.1}`: `abundancyIndex_mul_of_coprime` (stated unconditionally for coprime
    $n, m \in \mathbb{N}$);
  - `\label{Lemma 2.2}`: `abundancyIndex_lt_mul_left`;
  - `\label{Lemma 2.3}`: `abundancyIndex_prod_prime_pow_eq_geom_sum`,
    `abundancyIndex_prod_prime_pow_eq_sub_div`, `abundancyIndex_prod_prime_pow_eq` (stated for all
    exponents $\gamma_i \in \mathbb{N}$);
  - `\label{Lemma 2.4}`: `abundancyIndex_prod_prime_pow_le_of_le` (stated for all exponents
    $\gamma_i \in \mathbb{N}$);
  - `\label{Lemma 2.5}`: `abundancyIndex_prod_prime_pow_lt` (with explicit nonemptiness $k > 0$);
  - Section 3 (`\label{thm 3.1}` opening): `abundancyIndex_fourteen`, `IsFriendOfFourteen`,
    `isFriendOfFourteen_def`, `isFriendOfFourteen_iff`, `IsFriendOfFourteen.pos`,
    `IsFriendOfFourteen.ne_zero`, `IsFriendOfFourteen.ne_fourteen`,
    `IsFriendOfFourteen.abundancyIndex_eq`, `IsFriendOfFourteen.seven_mul_sigma_one_eq`,
    `not_isFriendOfFourteen_of_le_fourteen`, `IsFriendOfFourteen.fourteen_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_11694

open scoped ArithmeticFunction.sigma

/-- Weak multiplicativity of the abundancy index: for any coprime $n, m \in \mathbb{N}$,
$(n m).\mathrm{abundancyIndex} = n.\mathrm{abundancyIndex} \cdot m.\mathrm{abundancyIndex}$. -/
theorem abundancyIndex_mul_of_coprime {n m : ℕ} (hcop : n.Coprime m) :
    (n * m).abundancyIndex = n.abundancyIndex * m.abundancyIndex :=
  hcop.abundancyIndex_mul

/-- Strict left-multiplication monotonicity of the abundancy index: for $\gamma, n \in \mathbb{N}$
with $\gamma > 1$ and $n > 0$, $n.\mathrm{abundancyIndex} < (\gamma n).\mathrm{abundancyIndex}$. -/
theorem abundancyIndex_lt_mul_left {γ n : ℕ} (hγ : 1 < γ) (hn : 0 < n) :
    n.abundancyIndex < (γ * n).abundancyIndex := by
  rw [Nat.mul_comm]
  exact Nat.abundancyIndex_lt_mul_right hn.ne' hγ

/-- Geometric-sum product identity for the abundancy index of a finite product of powers of
pairwise distinct primes $p_0, \dots, p_{k-1}$ with exponents $\gamma_0, \dots, \gamma_{k-1} \in
\mathbb{N}$. -/
theorem abundancyIndex_prod_prime_pow_eq_geom_sum {k : ℕ} {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex =
      ∏ i : Fin k, ∑ j ∈ Finset.range (γ i + 1), ((p i : ℚ) ^ j)⁻¹ :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_geom_sum hp hpinj

/-- Closed-form rational product identity for the abundancy index of a finite product of powers
of pairwise distinct primes $p_0, \dots, p_{k-1}$ with exponents $\gamma_0, \dots, \gamma_{k-1}
\in \mathbb{N}$. -/
theorem abundancyIndex_prod_prime_pow_eq_sub_div {k : ℕ} {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex =
      ∏ i : Fin k, ((p i : ℚ) ^ (γ i + 1) - 1) / ((p i : ℚ) ^ γ i * ((p i : ℚ) - 1)) :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_sub_div hp hpinj

/-- Combined geometric-sum and closed-form rational product identities for the abundancy index of
a finite product of powers of pairwise distinct primes $p_0, \dots, p_{k-1}$ with exponents
$\gamma_0, \dots, \gamma_{k-1} \in \mathbb{N}$. -/
theorem abundancyIndex_prod_prime_pow_eq {k : ℕ} {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex =
      ∏ i : Fin k, ∑ j ∈ Finset.range (γ i + 1), ((p i : ℚ) ^ j)⁻¹ ∧
      (∏ i : Fin k, ∑ j ∈ Finset.range (γ i + 1), ((p i : ℚ) ^ j)⁻¹) =
        ∏ i : Fin k, ((p i : ℚ) ^ (γ i + 1) - 1) / ((p i : ℚ) ^ γ i * ((p i : ℚ) - 1)) := by
  have h1 := abundancyIndex_prod_prime_pow_eq_geom_sum (γ := γ) hp hpinj
  have h2 := abundancyIndex_prod_prime_pow_eq_sub_div (γ := γ) hp hpinj
  exact ⟨h1, h1.symm.trans h2⟩

/-- Prime-base antitonicity for finite products of prime powers: for pairwise distinct primes
$p_0, \dots, p_{k-1}$, pairwise distinct primes $q_0, \dots, q_{k-1}$ with $p_i \le q_i$ for all
$i$, and any exponents $\gamma_0, \dots, \gamma_{k-1} \in \mathbb{N}$,
$\bigl(\prod_i q_i^{\gamma_i}\bigr).\mathrm{abundancyIndex} \le
\bigl(\prod_i p_i^{\gamma_i}\bigr).\mathrm{abundancyIndex}$. -/
theorem abundancyIndex_prod_prime_pow_le_of_le {k : ℕ} {p q γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p)
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (hpq : ∀ i, p i ≤ q i) :
    (∏ i : Fin k, q i ^ γ i).abundancyIndex ≤ (∏ i : Fin k, p i ^ γ i).abundancyIndex :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_le_of_le hp hpinj hq hqinj hpq

/-- Strict rational Euler-product upper bound for a nonempty ($k > 0$) finite product of powers
of pairwise distinct primes $p_0, \dots, p_{k-1}$ with exponents $\gamma_0, \dots, \gamma_{k-1}
\in \mathbb{N}$. -/
theorem abundancyIndex_prod_prime_pow_lt {k : ℕ} (hk : 0 < k) {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex <
      ∏ i : Fin k, (p i : ℚ) / ((p i : ℚ) - 1) :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_lt hk hp hpinj

/-- The abundancy index of $14$ is $12 / 7$. -/
@[simp] theorem abundancyIndex_fourteen : (14 : ℕ).abundancyIndex = 12 / 7 := by decide +kernel

/-- Predicate asserting that $F \in \mathbb{N}$ is a friend of $14$, i.e. `Nat.AreFriends F 14`. -/
def IsFriendOfFourteen (F : ℕ) : Prop := PaperLib.Nat.AreFriends F 14 deriving Decidable

/-- Definitional unfolding of `IsFriendOfFourteen`. -/
theorem isFriendOfFourteen_def (F : ℕ) :
    IsFriendOfFourteen F ↔ PaperLib.Nat.AreFriends F 14 := Iff.rfl

/-- Characterization of `IsFriendOfFourteen F` via positivity, $F \ne 14$, and
$F.\mathrm{abundancyIndex} = 12 / 7$. -/
@[simp, grind =]
theorem isFriendOfFourteen_iff {F : ℕ} :
    IsFriendOfFourteen F ↔ 0 < F ∧ F ≠ 14 ∧ F.abundancyIndex = 12 / 7 := by
  rw [isFriendOfFourteen_def, PaperLib.Nat.areFriends_iff, abundancyIndex_fourteen]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, by decide, h3, h4⟩⟩

/-- Every friend of $14$ is strictly positive. -/
theorem IsFriendOfFourteen.pos {F : ℕ} (hF : IsFriendOfFourteen F) : 0 < F :=
  (isFriendOfFourteen_iff.mp hF).1

/-- Every friend of $14$ is nonzero. -/
theorem IsFriendOfFourteen.ne_zero {F : ℕ} (hF : IsFriendOfFourteen F) : F ≠ 0 :=
  hF.pos.ne'

/-- Every friend of $14$ is distinct from $14$. -/
theorem IsFriendOfFourteen.ne_fourteen {F : ℕ} (hF : IsFriendOfFourteen F) : F ≠ 14 :=
  (isFriendOfFourteen_iff.mp hF).2.1

/-- Every friend $F$ of $14$ has abundancy index $12 / 7$. -/
theorem IsFriendOfFourteen.abundancyIndex_eq {F : ℕ} (hF : IsFriendOfFourteen F) :
    F.abundancyIndex = 12 / 7 :=
  (isFriendOfFourteen_iff.mp hF).2.2

/-- Integer cross-multiplication identity $7 \sigma_1(F) = 12 F$ for any friend $F$ of $14$. -/
theorem IsFriendOfFourteen.seven_mul_sigma_one_eq {F : ℕ} (hF : IsFriendOfFourteen F) :
    7 * σ 1 F = 12 * F := by
  have hmul : σ 1 F * 14 = σ 1 14 * F := ((isFriendOfFourteen_def F).mp hF).sigma_one_mul_eq
  have h14 : σ 1 14 = 24 := by decide
  rw [h14] at hmul
  omega

/-- No natural number $F \le 14$ is a friend of $14$. -/
theorem not_isFriendOfFourteen_of_le_fourteen {F : ℕ} (hF14 : F ≤ 14) :
    ¬ IsFriendOfFourteen F := by
  intro hF
  have hmul : 7 * σ 1 F = 12 * F := hF.seven_mul_sigma_one_eq
  have hcop : Nat.Coprime 7 12 := by decide
  obtain ⟨k, rfl⟩ := hcop.dvd_of_dvd_mul_left ⟨σ 1 F, hmul.symm⟩
  have hpos : 0 < 7 * k := hF.pos
  have hne : 7 * k ≠ 14 := hF.ne_fourteen
  have hk : k = 1 := by omega
  subst hk
  have h7 : σ 1 (7 * 1) = 8 := by decide
  omega

/-- Every friend $F$ of $14$ satisfies $14 < F$. -/
theorem IsFriendOfFourteen.fourteen_lt {F : ℕ} (hF : IsFriendOfFourteen F) : 14 < F :=
  Nat.lt_of_not_ge fun hle ↦ not_isFriendOfFourteen_of_le_fourteen hle hF

end Papers.arxiv_2503_11694
