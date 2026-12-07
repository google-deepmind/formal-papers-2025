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

public import PaperLib.NumberTheory.Zsqrtd.EisensteinNormRepresentation
public import Papers.arxiv_2508_14937.CubicIdentity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Characterization of Nontrivial Solutions and Prime Factors of $n^2 + n + 1$

Formalization of Sections 3, 4, and 5 of Hajrudin Fejzić,
*"Nontrivial Solutions to a Cubic Identity and the Factorization of $n^2+n+1$"*,
`arXiv:2508.14937v4`:

1. **Representation by norm (`Theorem \ref{th1}`)**: `representation_by_norm_iff` and
   `representation_by_norm_count` specializing the Euler–Gauss representation formula for
   $a^2 + ab + b^2 = n$.
2. **Prime divisors of $n^2 + n + 1$ (`Lemma \ref{lem:prime_divisors}`)**: `quadFormN`,
   `prime_dvd_quadFormN`, `factorization_three_quadFormN_le_one`, and
   `factorization_three_quadFormN_eq_one`.
3. **Unit orbits and positive representations (`Lemma \ref{l1}`)**: `quadFormN_not_isSquare`,
   `orbit_existsUnique_positive_sol`, `posRepSet`, `posRepCount`,
   `six_mul_posRepCount_eq_normRepCount`, and `posRepCount_eq`.
4. **Main characterization (`Theorem \ref{th2}`)**:
   `exists_nontrivialPositiveSol_iff_two_prime_factors_mod_three_eq_one`.
5. **Prime and $3p$ corollary (`Corollary \ref{c}`)**:
   `exists_nontrivialPositiveSol_iff_ne_prime_and_ne_three_mul_prime`.

## Main declarations

- `Papers.arxiv_2508_14937.representation_by_norm_iff`,
  `Papers.arxiv_2508_14937.representation_by_norm_exists_iff`,
  `Papers.arxiv_2508_14937.representation_by_norm_count`.
- `Papers.arxiv_2508_14937.quadFormN`,
  `Papers.arxiv_2508_14937.prime_dvd_quadFormN`,
  `Papers.arxiv_2508_14937.factorization_three_quadFormN_le_one`,
  `Papers.arxiv_2508_14937.factorization_three_quadFormN_eq_one`.
- `Papers.arxiv_2508_14937.quadFormN_not_isSquare`,
  `Papers.arxiv_2508_14937.orbit_existsUnique_positive_sol`,
  `Papers.arxiv_2508_14937.orbit_existsUnique_positive_sol_witness`,
  `Papers.arxiv_2508_14937.posRepSet`,
  `Papers.arxiv_2508_14937.posRepCount`,
  `Papers.arxiv_2508_14937.posRepCount_def`,
  `Papers.arxiv_2508_14937.posRepCount_eq`.
- `Papers.arxiv_2508_14937.exists_nontrivialPositiveSol_iff_two_prime_factors_mod_three_eq_one`,
  `Papers.arxiv_2508_14937.exists_nontrivialQuadSol_iff_two_prime_factors_mod_three_eq_one`,
  `Papers.arxiv_2508_14937.not_literal_th2_without_one_n`,
  `Papers.arxiv_2508_14937.exists_nontrivialPositiveSol_iff_ne_prime_and_ne_three_mul_prime`,
  `Papers.arxiv_2508_14937.not_literal_corollary_without_one_le`.

## Source correspondence

- `mladen7.tex` lines 98–105 (`Theorem \ref{th1}`),
  lines 164–212 (`Theorem \ref{th2}`, `Lemma \ref{l1}`), and lines 219–259
  (`Lemma \ref{lem:prime_divisors}`, `Corollary \ref{c}`).

## Formalization Notes

- `mladen7.tex` lines 68, 85, and 174 omit the trivial solution
  $(k, x) = (0, n + 1)$ (equivalently $(a, b) = (1, n)$, which is excluded in the proof on
  line 211); included in `IsNontrivialPositiveSol` and `IsNontrivialQuadSol`.
- `mladen7.tex` lines 249–255 omit $1 \le n$ in `Corollary \ref{c}`
  (for $n = 0$, $N = 1$ is neither prime nor $3p$, yet no nontrivial solution exists); included in
  `exists_nontrivialPositiveSol_iff_ne_prime_and_ne_three_mul_prime`.
-/

public section

namespace Papers.arxiv_2508_14937

open QuadraticAlgebra QuadraticAlgebra.EisensteinInt

/-! ### Theorem 1: Representation by norm -/

/-- Theorem 1 (existence): a positive integer $n > 0$ is representable as $a^2 + ab + b^2$ for
some integers $a, b$ if and only if every prime $q \equiv 2 \pmod 3$ divides $n$ to an even
power. -/
theorem representation_by_norm_iff {n : ℕ} (hn : 0 < n) :
    (normRepSet n).Nonempty ↔
      ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q) :=
  nonempty_normRepSet_iff hn

/-- Explicit existential form of norm representability: a positive integer $n > 0$ can be written
as $a^2 + ab + b^2 = n$ for some $a, b \in \mathbb{Z}$ if and only if every prime
$q \equiv 2 \pmod 3$ divides $n$ to an even power. -/
theorem representation_by_norm_exists_iff {n : ℕ} (hn : 0 < n) :
    (∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = n) ↔
      ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q) := by
  rw [← representation_by_norm_iff hn]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨(a, b), mem_normRepSet.mpr h⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, mem_normRepSet.mp hp⟩⟩

/-- Theorem 1 (count): if $n > 0$ and every prime $q \equiv 2 \pmod 3$ divides $n$ to an even
power, then the number of integer representations $(a, b) \in \mathbb{Z}^2$ of $n = a^2 + ab + b^2$
is $6 \prod_{p \mid n,\, p \equiv 1 \pmod 3} (v_p(n) + 1)$. -/
theorem representation_by_norm_count {n : ℕ} (hn : 0 < n)
    (heven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q)) :
    normRepCount n =
      6 * ∏ p ∈ n.primeFactors with p % 3 = 1, (n.factorization p + 1) :=
  normRepCount_eq_six_mul_prod hn heven

/-! ### Lemma 2: Prime divisors of $n^2 + n + 1$ -/

/-- The target norm $N(n) = n^2 + n + 1$. -/
@[expose] def quadFormN (n : ℕ) : ℕ :=
  n ^ 2 + n + 1

/-- Definitional formula for `quadFormN`. -/
lemma quadFormN_def (n : ℕ) : quadFormN n = n ^ 2 + n + 1 := rfl

/-- `quadFormN n` is strictly positive for all $n \in \mathbb{N}$. -/
lemma quadFormN_pos (n : ℕ) : 0 < quadFormN n := by
  simp [quadFormN]

/-- Lemma 2 (part 1): every prime $p$ dividing $n^2 + n + 1$ satisfies $p = 3$ or
$p \equiv 1 \pmod 3$. -/
theorem prime_dvd_quadFormN {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n ^ 2 + n + 1) :
    p = 3 ∨ p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod0 : ((n ^ 2 + n + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (n ^ 2 + n + 1) p).mpr hdvd
  push_cast at hmod0
  have hcube : (n : ZMod p) ^ 3 = 1 := by
    have hfac : ((n : ZMod p) - 1) * ((n : ZMod p) ^ 2 + (n : ZMod p) + 1) = 0 := by
      rw [hmod0, mul_zero]
    linear_combination hfac
  have hn_ne : (n : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hcube
    exact zero_ne_one hcube
  let u : (ZMod p)ˣ := Units.mk0 (n : ZMod p) hn_ne
  have hu3 : u ^ 3 = 1 := by
    ext
    simp [u, hcube]
  have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  rcases (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (orderOf u) hord_dvd) with h1 | h3
  · left
    have hu1 : (n : ZMod p) = 1 := by
      have := orderOf_eq_one_iff.mp h1
      simpa [u] using congr_arg Units.val this
    rw [hu1] at hmod0
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hmod0
    have hp3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    exact (Nat.prime_three.eq_one_or_self_of_dvd p hp3).resolve_left hp.ne_one
  · right
    have hdvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [← h3]
      exact orderOf_dvd_card
    rw [ZMod.card_units] at hdvd_card
    have hp2 : 2 ≤ p := hp.two_le
    omega

/-- $9$ never divides $n^2 + n + 1$, so $v_3(n^2 + n + 1) \le 1$ for all $n \in \mathbb{N}$. -/
theorem factorization_three_quadFormN_le_one (n : ℕ) :
    (n ^ 2 + n + 1).factorization 3 ≤ 1 := by
  have hnot9 : ¬ (9 ∣ n ^ 2 + n + 1) := by
    intro h9
    have h3 : 3 ∣ n ^ 2 + n + 1 := dvd_trans (by decide : 3 ∣ 9) h9
    have hn_mod1 : n % 3 = 1 := by
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · exfalso
        have hrem : (n ^ 2 + n + 1) % 3 = ((n % 3) ^ 2 + (n % 3) + 1) % 3 := by
          simp [sq, Nat.add_mod, Nat.mul_mod]
        rw [h0] at hrem
        omega
      · exact h1
      · exfalso
        have hrem : (n ^ 2 + n + 1) % 3 = ((n % 3) ^ 2 + (n % 3) + 1) % 3 := by
          simp [sq, Nat.add_mod, Nat.mul_mod]
        rw [h2] at hrem
        omega
    set q := n / 3
    have hnk : n = 3 * q + 1 := by omega
    rw [hnk] at h9
    have hfac : (3 * q + 1) ^ 2 + (3 * q + 1) + 1 = 3 * (3 * q ^ 2 + 3 * q + 1) := by ring
    rw [hfac] at h9
    rcases h9 with ⟨c, hc⟩
    omega
  have hne0 : n ^ 2 + n + 1 ≠ 0 := by omega
  have hnot_pow : ¬ (3 ^ 2 ∣ n ^ 2 + n + 1) := by
    simpa using hnot9
  have hnot_le2 : ¬ (2 ≤ (n ^ 2 + n + 1).factorization 3) :=
    fun h2 ↦ hnot_pow ((Nat.prime_three.pow_dvd_iff_le_factorization hne0).mpr h2)
  omega

/-- Lemma 2 (part 2): if $3$ divides $n^2 + n + 1$, then $3$ appears with exponent $1$ in the
prime factorization of $n^2 + n + 1$. -/
theorem factorization_three_quadFormN_eq_one {n : ℕ} (h3 : 3 ∣ n ^ 2 + n + 1) :
    (n ^ 2 + n + 1).factorization 3 = 1 := by
  have hle := factorization_three_quadFormN_le_one n
  have hpos : 1 ≤ (n ^ 2 + n + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) h3
  omega

/-! ### Lemma 1: Unit orbits and positive representations -/

/-- For $n \ge 1$, $N(n) = n^2 + n + 1$ lies strictly between $n^2$ and $(n + 1)^2$, so it is
never a perfect square in $\mathbb{Z}$. -/
theorem quadFormN_not_isSquare {n : ℕ} (hn : 1 ≤ n) : ¬ IsSquare ((quadFormN n : ℕ) : ℤ) := by
  rintro ⟨r, hr⟩
  rw [quadFormN_def] at hr
  push_cast at hr
  set m := |r|
  have hm_nonneg : 0 ≤ m := abs_nonneg r
  have habs_sq : m ^ 2 = (n : ℤ) ^ 2 + (n : ℤ) + 1 := by
    simp only [m, sq] at *; rw [abs_mul_abs_self]; exact hr.symm
  have hlo : (n : ℤ) < m := by
    by_contra hle
    have : m ^ 2 ≤ (n : ℤ) ^ 2 := pow_le_pow_left₀ hm_nonneg (not_lt.mp hle) 2
    nlinarith
  have hhi : m < (n : ℤ) + 1 := by
    by_contra hle
    have : ((n : ℤ) + 1) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (by positivity) (not_lt.mp hle) 2
    nlinarith
  omega

/-- Lemma 1: if $N \in \mathbb{Z}$ is not a square and $a^2 + ab + b^2 = N$, then the unit orbit
of $a + b\omega$ contains a unique positive representation $(a', b')$ ($a' > 0, b' > 0$) of $N$. -/
theorem orbit_existsUnique_positive_sol {N : ℤ} (hnsq : ¬ IsSquare N) {a b : ℤ}
    (h : a ^ 2 + a * b + b ^ 2 = N) :
    ∃! p : ℤ × ℤ,
      (⟨p.1, p.2⟩ : EisensteinInt) ∈ orbitFinset ⟨a, b⟩ ∧ 0 < p.1 ∧ 0 < p.2 := by
  have hznorm : (⟨a, b⟩ : EisensteinInt).norm = N := by
    rw [norm_mk]; exact h
  obtain ⟨w, ⟨hw_orb, hw_pos⟩, hw_uniq⟩ :=
    existsUnique_isPositiveCoords_of_not_isSquare (hznorm ▸ hnsq)
  refine ⟨(w.re, w.im), ⟨hw_orb, hw_pos⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨horb', ha', hb'⟩
  have heq : (⟨a', b'⟩ : EisensteinInt) = w := hw_uniq ⟨a', b'⟩ ⟨horb', ha', hb'⟩
  ext
  · exact congr_arg QuadraticAlgebra.re heq
  · exact congr_arg QuadraticAlgebra.im heq

/-- Concrete non-positive witness for `orbit_existsUnique_positive_sol` at $N = 7$:
$7$ is not a perfect square in $\mathbb{Z}$ and $(-2)^2 + (-2)(-1) + (-1)^2 = 7$. -/
theorem orbit_existsUnique_positive_sol_witness :
    ¬ IsSquare (7 : ℤ) ∧ (-2 : ℤ) ^ 2 + (-2) * (-1) + (-1) ^ 2 = 7 := by
  refine ⟨?_, by decide⟩
  rintro ⟨r, hr⟩
  have hcases : r ≤ -3 ∨ (-2 ≤ r ∧ r ≤ 2) ∨ 3 ≤ r := by omega
  rcases hcases with h | ⟨h1, h2⟩ | h <;> nlinarith

/-- The set of positive representations $(a, b) \in \mathbb{Z}^2$ ($a > 0, b > 0$) of
$a^2 + ab + b^2 = n^2 + n + 1$. -/
@[expose] def posRepSet (n : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (quadFormN n : ℤ) ∧ 0 < p.1 ∧ 0 < p.2}

/-- Membership characterization for `posRepSet`. -/
@[simp] theorem mem_posRepSet {n : ℕ} {p : ℤ × ℤ} :
    p ∈ posRepSet n ↔
      p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (quadFormN n : ℤ) ∧ 0 < p.1 ∧ 0 < p.2 := Iff.rfl

/-- `posRepSet n` is finite for every $n \in \mathbb{N}$. -/
theorem posRepSet_finite (n : ℕ) : (posRepSet n).Finite :=
  (normRepSet_finite (quadFormN_pos n)).subset fun _ hp ↦ hp.1

/-- The number of positive integer solutions $(a, b)$ ($a > 0, b > 0$) to
$a^2 + ab + b^2 = n^2 + n + 1$. -/
@[expose] noncomputable def posRepCount (n : ℕ) : ℕ :=
  (posRepSet n).ncard

/-- Definitional formula for `posRepCount`. -/
theorem posRepCount_def (n : ℕ) : posRepCount n = (posRepSet n).ncard := rfl

private lemma norm_eq_one_of_isUnit {z : EisensteinInt} (hz : IsUnit z) : z.norm = 1 := by
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  have hmul : z.norm * w.norm = 1 := by rw [← map_mul, hw, map_one]
  have hz0 : 0 ≤ z.norm := by
    rw [norm_eq]
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have hw0 : 0 ≤ w.norm := by
    rw [norm_eq]
    nlinarith [sq_nonneg (2 * w.re + w.im), sq_nonneg w.im]
  have hzne : z.norm ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  have hwne : w.norm ≠ 0 := by
    intro h; rw [h, mul_zero] at hmul; exact zero_ne_one hmul
  have hz1 : 1 ≤ z.norm := by omega
  have hw1 : 1 ≤ w.norm := by omega
  nlinarith

/-- For $n \ge 1$, each unit orbit of solutions to $a^2 + ab + b^2 = n^2 + n + 1$ has $6$ elements
and a unique positive element, so `6 * posRepCount n = normRepCount (quadFormN n)`. -/
theorem six_mul_posRepCount_eq_normRepCount {n : ℕ} (hn : 1 ≤ n) :
    6 * posRepCount n = normRepCount (quadFormN n) := by
  let := isDomain
  rw [normRepCount_def, posRepCount]
  let S : Set (EisensteinInt × (ℤ × ℤ)) := (unitFinset : Set EisensteinInt) ×ˢ posRepSet n
  have hS_fin : S.Finite := unitFinset.finite_toSet.prod (posRepSet_finite n)
  have hS_card : S.ncard = 6 * (posRepSet n).ncard := by
    rw [Set.ncard_prod, Set.ncard_coe_finset, card_unitFinset]
  rw [← hS_card]
  refine Set.ncard_congr
    (fun pair _ ↦ ((pair.fst * ⟨pair.snd.1, pair.snd.2⟩).re,
      (pair.fst * ⟨pair.snd.1, pair.snd.2⟩).im))
    (fun pair hpair ↦ ?_)
    (fun pair₁ pair₂ hpair₁ hpair₂ heq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [S, Set.mem_prod, Finset.mem_coe, mem_unitFinset_iff_isUnit,
      mem_posRepSet] at hpair ⊢
    rcases hpair with ⟨hu, hquad, _, _⟩
    have hunorm : pair.fst.norm = 1 := norm_eq_one_of_isUnit hu
    have hnorm : (pair.fst * (⟨pair.snd.1, pair.snd.2⟩ : EisensteinInt)).norm =
        (quadFormN n : ℤ) := by
      rw [map_mul, hunorm, one_mul, norm_mk]
      exact hquad
    rw [mem_normRepSet, ← norm_eq]
    exact hnorm
  · simp only [S, Set.mem_prod, Finset.mem_coe, mem_unitFinset_iff_isUnit,
      mem_posRepSet] at hpair₁ hpair₂
    rcases hpair₁ with ⟨hu₁, hquad₁, ha₁, hb₁⟩
    rcases hpair₂ with ⟨hu₂, hquad₂, ha₂, hb₂⟩
    have hz_eq : pair₁.fst * (⟨pair₁.snd.1, pair₁.snd.2⟩ : EisensteinInt) =
        pair₂.fst * (⟨pair₂.snd.1, pair₂.snd.2⟩ : EisensteinInt) := by
      ext
      · exact congr_arg Prod.fst heq
      · exact congr_arg Prod.snd heq
    let z₁ : EisensteinInt := ⟨pair₁.snd.1, pair₁.snd.2⟩
    let z₂ : EisensteinInt := ⟨pair₂.snd.1, pair₂.snd.2⟩
    have hz₂_orb : z₂ ∈ orbitFinset z₁ := by
      rw [mem_orbitFinset_iff_associated, Associated]
      rcases hu₁ with ⟨u₁, hu₁_eq⟩
      rcases hu₂ with ⟨u₂, hu₂_eq⟩
      refine ⟨u₁ * u₂⁻¹, ?_⟩
      calc
        z₁ * (u₁ * u₂⁻¹ : EisensteinIntˣ) =
            ((u₁ : EisensteinInt) * z₁) * (u₂⁻¹ : EisensteinIntˣ) := by
          rw [Units.val_mul]; ring
        _ = ((u₂ : EisensteinInt) * z₂) * (u₂⁻¹ : EisensteinIntˣ) := by
          rw [hu₁_eq, hu₂_eq, hz_eq]
        _ = z₂ * ((u₂ : EisensteinInt) * (u₂⁻¹ : EisensteinIntˣ)) := by ring
        _ = z₂ := by simp
    have hznorm₁ : z₁.norm = (quadFormN n : ℤ) := by
      rw [norm_mk]; exact hquad₁
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_isPositiveCoords_of_not_isSquare (hznorm₁ ▸ quadFormN_not_isSquare hn)
    have hz₁_self : z₁ ∈ orbitFinset z₁ := by
      rw [mem_orbitFinset_iff_associated]
    have hz₁₂ : z₁ = z₂ :=
      (huniq z₁ ⟨hz₁_self, ha₁, hb₁⟩).trans (huniq z₂ ⟨hz₂_orb, ha₂, hb₂⟩).symm
    have hp_eq : pair₁.snd = pair₂.snd := by
      ext
      · exact congr_arg QuadraticAlgebra.re hz₁₂
      · exact congr_arg QuadraticAlgebra.im hz₁₂
    have hz₁_ne : z₁ ≠ 0 := by
      intro h0
      have : z₁.re = 0 := congr_arg QuadraticAlgebra.re h0
      simp [z₁] at this
      omega
    have hu_eq : pair₁.fst = pair₂.fst := by
      have hmul : pair₁.fst * z₁ = pair₂.fst * z₁ := by
        calc
          pair₁.fst * z₁ = pair₂.fst * z₂ := hz_eq
          _ = pair₂.fst * z₁ := by rw [hz₁₂]
      exact mul_right_cancel₀ hz₁_ne hmul
    exact Prod.ext hu_eq hp_eq
  · rw [mem_normRepSet] at hp
    let z : EisensteinInt := ⟨p.1, p.2⟩
    have hznorm : z.norm = (quadFormN n : ℤ) := by
      rw [norm_mk]; exact hp
    obtain ⟨w, ⟨hw_orb, hw_pos⟩, _⟩ :=
      existsUnique_isPositiveCoords_of_not_isSquare (hznorm ▸ quadFormN_not_isSquare hn)
    rw [mem_orbitFinset_iff_associated, Associated] at hw_orb
    rcases hw_orb with ⟨u, hu⟩
    have hunorm : (u : EisensteinInt).norm = 1 := norm_eq_one_of_isUnit u.isUnit
    have hw_norm : w.norm = (quadFormN n : ℤ) := by
      rw [← hu, map_mul, hunorm, mul_one, hznorm]
    refine ⟨((u⁻¹ : EisensteinIntˣ), (w.re, w.im)), ?_, ?_⟩
    · simp only [S, Set.mem_prod, Finset.mem_coe, mem_unitFinset_iff_isUnit, mem_posRepSet]
      refine ⟨Units.isUnit _, ?_, hw_pos⟩
      rw [← norm_eq]
      exact hw_norm
    · have hprod : (u⁻¹ : EisensteinIntˣ) * w = z := by
        calc
          (u⁻¹ : EisensteinIntˣ) * w = (u⁻¹ : EisensteinIntˣ) * (z * (u : EisensteinIntˣ)) := by
            rw [hu]
          _ = z * ((u⁻¹ : EisensteinIntˣ) * (u : EisensteinIntˣ)) := by ring
          _ = z := by simp
      ext
      · exact congr_arg QuadraticAlgebra.re hprod
      · exact congr_arg QuadraticAlgebra.im hprod

/-- Exact count of positive solutions $(a, b)$ ($a > 0, b > 0$) to $a^2 + ab + b^2 = n^2 + n + 1$
for $n \ge 1$:
$m = \prod_{p \mid n^2 + n + 1,\, p \equiv 1 \pmod 3} (v_p(n^2 + n + 1) + 1)$. -/
theorem posRepCount_eq {n : ℕ} (hn : 1 ≤ n) :
    posRepCount n =
      ∏ p ∈ (quadFormN n).primeFactors with p % 3 = 1, ((quadFormN n).factorization p + 1) := by
  have heven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even ((quadFormN n).factorization q) := by
    intro q hq hq3
    have hnot_dvd : ¬ q ∣ quadFormN n := by
      intro hdvd
      rcases prime_dvd_quadFormN hq hdvd with rfl | h1 <;> omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
    exact Even.zero
  have h6 := six_mul_posRepCount_eq_normRepCount hn
  rw [normRepCount_eq_six_mul_prod (quadFormN_pos n) heven] at h6
  exact Nat.mul_left_cancel (by decide : 0 < 6) h6

private lemma posRepCount_one_eq_one : posRepCount 1 = 1 := by
  rw [posRepCount_eq le_rfl]
  have h1 : quadFormN 1 = 3 := rfl
  rw [h1, Nat.prime_three.primeFactors]
  simp

/-! ### Theorem 2: Characterization of nontrivial solutions -/

private lemma prod_succ_ge_three_of_two_le_sum {s : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ p ∈ s, 1 ≤ f p) (hsum : 2 ≤ ∑ p ∈ s, f p) :
    3 ≤ ∏ p ∈ s, (f p + 1) := by
  by_cases hcard : s.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      simp at hsum
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.sum_singleton, Finset.prod_singleton] at hsum ⊢
      omega
  · have hcard2 : 2 ≤ s.card := by omega
    obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq hcard2
    have hle : ∏ p ∈ t, (f p + 1) ≤ ∏ p ∈ s, (f p + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le hts fun p _ _ ↦ Nat.le_add_left 1 (f p)
    have hge4 : 4 ≤ ∏ p ∈ t, (f p + 1) := by
      have h2 : ∏ _p ∈ t, 2 ≤ ∏ p ∈ t, (f p + 1) := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have := hpos p (hts hp)
        omega
      simpa [ht2] using h2
    omega

private lemma prod_succ_le_two_of_sum_lt_two {s : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ p ∈ s, 1 ≤ f p) (hsum : ∑ p ∈ s, f p < 2) :
    ∏ p ∈ s, (f p + 1) ≤ 2 := by
  have hcard : s.card ≤ 1 := by
    by_contra hgt
    have hcard2 : 2 ≤ s.card := by omega
    obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq hcard2
    have hge2 : 2 ≤ ∑ p ∈ s, f p := by
      have hle : ∑ p ∈ t, f p ≤ ∑ p ∈ s, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ Nat.zero_le _
      have h1 : ∑ _p ∈ t, 1 ≤ ∑ p ∈ t, f p := Finset.sum_le_sum fun p hp ↦ hpos p (hts hp)
      simp [ht2] at h1
      omega
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton, Finset.prod_singleton] at hsum ⊢
    omega

/-- Theorem 2: the modified cubic identity $\sigma^3(n) + x^3 - k^3 = (\sigma(n) + x - k)^2$
has a nontrivial positive solution $(k, x)$ if and only if $N = n^2 + n + 1$ has at least two
prime factors congruent to $1 \pmod 3$, counted with multiplicity. -/
theorem exists_nontrivialPositiveSol_iff_two_prime_factors_mod_three_eq_one (n : ℕ) :
    (∃ k x : ℤ, IsNontrivialPositiveSol k x n) ↔
      2 ≤ ∑ p ∈ (quadFormN n).primeFactors with p % 3 = 1, (quadFormN n).factorization p := by
  rw [exists_nontrivialPositiveSol_iff_exists_nontrivialQuadSol]
  let S₁ := (quadFormN n).primeFactors.filter (fun p ↦ p % 3 = 1)
  have hpos_fac : ∀ p ∈ S₁, 1 ≤ (quadFormN n).factorization p := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    obtain ⟨hp_prime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
    exact hp_prime.factorization_pos_of_dvd (quadFormN_pos n).ne' hdvd
  constructor
  · rintro ⟨a, b, hsol⟩
    rw [isNontrivialQuadSol_def] at hsol
    rcases hsol with ⟨hquad, ha, hb, _, htriv1, htriv2⟩
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero] at hquad
      norm_num at hquad
      nlinarith
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hcount : posRepCount n = ∏ p ∈ S₁, ((quadFormN n).factorization p + 1) :=
        posRepCount_eq hn1
      have hm_le2 : posRepCount n ≤ 2 := hcount ▸ prod_succ_le_two_of_sum_lt_two hpos_fac hlt
      have hp1_mem : ((n : ℤ), 1) ∈ posRepSet n := by
        simp only [mem_posRepSet, quadFormN_def]
        push_cast
        exact ⟨by ring, by omega, by decide⟩
      have hp2_mem : (1, (n : ℤ)) ∈ posRepSet n := by
        simp only [mem_posRepSet, quadFormN_def]
        push_cast
        exact ⟨by ring, by decide, by omega⟩
      have hab_mem : (a, b) ∈ posRepSet n := by
        simp only [mem_posRepSet, quadFormN_def]
        exact ⟨hquad, ha, hb⟩
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · have hcard1 : (posRepSet 1).ncard = 1 := posRepCount_one_eq_one
        have htriv1' : (a, b) ≠ (1, 1) := by simpa using htriv1
        have hsub : ({(1, 1), (a, b)} : Set (ℤ × ℤ)) ⊆ posRepSet 1 := by
          intro x hx
          rcases hx with rfl | rfl
          · simpa using hp1_mem
          · exact hab_mem
        have hle := Set.ncard_le_ncard hsub (posRepSet_finite 1)
        rw [Set.ncard_pair htriv1'.symm, hcard1] at hle
        omega
      · have hdistinct : ({((n : ℤ), 1), (1, (n : ℤ)), (a, b)} : Set (ℤ × ℤ)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_pair htriv2.symm]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h)
          · have h1 := congr_arg Prod.fst h
            simp at h1
            omega
          · exact htriv1 h.symm
        have hsub : ({((n : ℤ), 1), (1, (n : ℤ)), (a, b)} : Set (ℤ × ℤ)) ⊆ posRepSet n := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact hp1_mem
          · exact hp2_mem
          · exact hab_mem
        have hle := Set.ncard_le_ncard hsub (posRepSet_finite n)
        rw [hdistinct] at hle
        change (posRepSet n).ncard ≤ 2 at hm_le2
        omega
  · intro hsum
    have hn1 : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      have h0 : quadFormN 0 = 1 := rfl
      simp [h0] at hsum
    have hcount : posRepCount n = ∏ p ∈ S₁, ((quadFormN n).factorization p + 1) :=
      posRepCount_eq hn1
    have hm_ge3 : 3 ≤ posRepCount n := by
      rw [hcount]
      exact prod_succ_ge_three_of_two_le_sum hpos_fac hsum
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1_eq : n = 1 := by omega
      subst hn1_eq
      have h1 := posRepCount_one_eq_one
      omega
    let T : Set (ℤ × ℤ) := {((n : ℤ), 1), (1, (n : ℤ))}
    have hT_sub : T ⊆ posRepSet n := by
      intro x hx
      rcases hx with rfl | rfl
      · simp only [mem_posRepSet, quadFormN_def]
        push_cast
        exact ⟨by ring, by omega, by decide⟩
      · simp only [mem_posRepSet, quadFormN_def]
        push_cast
        exact ⟨by ring, by decide, by omega⟩
    have hT_card : T.ncard = 2 := by
      apply Set.ncard_pair
      intro h
      have h1 := congr_arg Prod.fst h
      simp at h1
      omega
    have hdiff_card : 1 ≤ (posRepSet n \ T).ncard := by
      rw [Set.ncard_sdiff hT_sub, hT_card]
      change 3 ≤ (posRepSet n).ncard at hm_ge3
      omega
    obtain ⟨⟨a, b⟩, hmem_diff⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : (posRepSet n \ T).ncard ≠ 0)
    obtain ⟨⟨hquad, ha, hb⟩, hnotT⟩ := hmem_diff
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnotT
    rcases hnotT with ⟨htriv1, htriv2⟩
    by_cases hdiag : a = b + 2
    · have hba_mem : (b, a) ∈ posRepSet n := by
        simp only [mem_posRepSet, quadFormN_def] at hquad ⊢
        push_cast at hquad ⊢
        exact ⟨by linarith, hb, ha⟩
      have hba_notT : (b, a) ∉ T := by
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · apply htriv2
          have h1 := congr_arg Prod.fst h
          have h2 := congr_arg Prod.snd h
          simp at h1 h2
          ext <;> simp [h1, h2]
        · apply htriv1
          have h1 := congr_arg Prod.fst h
          have h2 := congr_arg Prod.snd h
          simp at h1 h2
          ext <;> simp [h1, h2]
      have hba_diag : b ≠ a + 2 := by omega
      refine ⟨b, a, ?_⟩
      rw [isNontrivialQuadSol_def]
      simp only [quadFormN_def] at hquad
      push_cast at hquad ⊢
      exact ⟨by linarith, hb, ha, hba_diag,
        fun h ↦ hba_notT (Or.inl h), fun h ↦ hba_notT (Or.inr h)⟩
    · refine ⟨a, b, ?_⟩
      rw [isNontrivialQuadSol_def]
      exact ⟨hquad, ha, hb, hdiag, htriv1, htriv2⟩

/-- Quadratic-coordinate form of the main characterization: there exists a nontrivial positive
representation $(a, b)$ of $a^2 + ab + b^2 = n^2 + n + 1$ if and only if $n^2 + n + 1$ has at
least two prime factors congruent to $1 \pmod 3$, counted with multiplicity. -/
theorem exists_nontrivialQuadSol_iff_two_prime_factors_mod_three_eq_one (n : ℕ) :
    (∃ a b : ℤ, IsNontrivialQuadSol a b n) ↔
      2 ≤ ∑ p ∈ (quadFormN n).primeFactors with p % 3 = 1, (quadFormN n).factorization p := by
  rw [← exists_nontrivialPositiveSol_iff_exists_nontrivialQuadSol]
  exact exists_nontrivialPositiveSol_iff_two_prime_factors_mod_three_eq_one n

/-- Disproof of the literal quadratic characterization omitting the exclusion $(a, b) \ne (1, n)$:
at $n = 2$, $(a, b) = (1, 2)$ satisfies the remaining conditions while $2^2 + 2 + 1 = 7$ is prime,
contributing only one prime factor congruent to $1 \pmod 3$. -/
theorem not_literal_th2_without_one_n :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ((∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = (n : ℤ) ^ 2 + n + 1 ∧
          0 < a ∧ 0 < b ∧ a ≠ b + 2 ∧ b ≠ 1 ∧ a ≠ (n : ℤ)) ↔
        2 ≤ ∑ p ∈ (quadFormN n).primeFactors with p % 3 = 1, (quadFormN n).factorization p) := by
  intro h
  have h2 := (h 2 (by decide)).mp ⟨1, 2, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  have hq : quadFormN 2 = 7 := rfl
  have h7 : Nat.Prime 7 := by decide
  rw [hq, h7.primeFactors] at h2
  have hfilt : ({7} : Finset ℕ).filter (fun p ↦ p % 3 = 1) = {7} := by decide
  rw [hfilt, Finset.sum_singleton, h7.factorization_self] at h2
  omega

/-! ### Corollary 1: Characterization via primes and $3p$ -/

private lemma eq_three_pow_mul_prod_mod_three_eq_one {N : ℕ} (hN_pos : 0 < N)
    (hprime_div : ∀ p : ℕ, p.Prime → p ∣ N → p = 3 ∨ p % 3 = 1) :
    N = 3 ^ (N.factorization 3) *
      ∏ p ∈ N.primeFactors with p % 3 = 1, p ^ (N.factorization p) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN_pos) with h1 | hN1
    · subst h1
      simp
    · let r := N.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ N := Nat.minFac_dvd N
      let k := N.factorization r
      have hk1 : 1 ≤ k := hr.factorization_pos_of_dvd hN_pos.ne' hr_dvd
      let M := N / r ^ k
      have hrk_dvd : r ^ k ∣ N := Nat.ordProj_dvd N r
      have hN_eq : r ^ k * M = N := Nat.mul_div_cancel' hrk_dvd
      have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN_pos hrk_dvd) (pow_pos hr.pos k)
      have hrM_not_dvd : ¬ r ∣ M := Nat.not_dvd_ordCompl hr hN_pos.ne'
      have hM_lt : M < N := by
        have hrk_gt : 1 < r ^ k := one_lt_pow₀ hr.one_lt (by omega)
        nlinarith
      have hfac_N : N.factorization = (r ^ k).factorization + M.factorization := by
        rw [← hN_eq]
        exact Nat.factorization_mul (pow_ne_zero k hr.ne_zero) hM_pos.ne'
      have hfac_rk : (r ^ k).factorization = Finsupp.single r k := hr.factorization_pow
      have hdiv_M : ∀ p : ℕ, p.Prime → p ∣ M → p = 3 ∨ p % 3 = 1 :=
        fun p hp hpM ↦ hprime_div p hp (hpM.trans (Nat.div_dvd_of_dvd hrk_dvd))
      have ih_M := ih M hM_lt hM_pos hdiv_M
      have hpf_N : N.primeFactors = insert r M.primeFactors := by
        rw [← hN_eq, Nat.primeFactors_mul (pow_ne_zero k hr.ne_zero) hM_pos.ne',
          Nat.primeFactors_prime_pow (by omega : k ≠ 0) hr, Finset.singleton_union]
      have hr_not_mem_M : r ∉ M.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact fun ⟨_, hd, _⟩ ↦ hrM_not_dvd hd
      rcases hprime_div r hr hr_dvd with hr3 | hr1
      · have hv3_N : N.factorization 3 = k := by
          have : N.factorization r = k := rfl
          rwa [hr3] at this
        have hv3_M : M.factorization 3 = 0 := by
          rw [← hr3]
          exact Nat.factorization_eq_zero_of_not_dvd hrM_not_dvd
        have hprod_eq :
            (∏ p ∈ N.primeFactors with p % 3 = 1, p ^ (N.factorization p)) =
              ∏ p ∈ M.primeFactors with p % 3 = 1, p ^ (M.factorization p) := by
          rw [hpf_N, Finset.filter_insert]
          have hr_not1 : ¬ (r % 3 = 1) := by omega
          simp only [hr_not1, ↓reduceIte]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_ne : p ≠ r := by
            intro hpr
            have hmod : p % 3 = 1 := (Finset.mem_filter.mp hp).2
            omega
          simp [hfac_N, hfac_rk, hp_ne.symm]
        rw [hv3_N, hprod_eq]
        calc
          N = r ^ k * M := hN_eq.symm
          _ = 3 ^ k * (3 ^ (M.factorization 3) *
                ∏ p ∈ M.primeFactors with p % 3 = 1, p ^ (M.factorization p)) := by
              rw [hr3, ← ih_M]
          _ = 3 ^ k * ∏ p ∈ M.primeFactors with p % 3 = 1, p ^ (M.factorization p) := by
              rw [hv3_M, pow_zero, one_mul]
      · have hr_ne3 : r ≠ 3 := by omega
        have hv3_N : N.factorization 3 = M.factorization 3 := by
          simp [hfac_N, hfac_rk, hr_ne3.symm]
        have hprod_eq :
            (∏ p ∈ N.primeFactors with p % 3 = 1, p ^ (N.factorization p)) =
              r ^ k * ∏ p ∈ M.primeFactors with p % 3 = 1, p ^ (M.factorization p) := by
          rw [hpf_N, Finset.filter_insert]
          simp only [hr1, ↓reduceIte]
          have hr_not_filt : r ∉ M.primeFactors.filter (fun p ↦ p % 3 = 1) := by
            simp [hr_not_mem_M]
          rw [Finset.prod_insert hr_not_filt]
          have hkr : N.factorization r = k := rfl
          rw [hkr]
          congr 1
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_ne : p ≠ r := fun hpr ↦ hr_not_filt (hpr ▸ hp)
          simp [hfac_N, hfac_rk, hp_ne.symm]
        rw [hv3_N, hprod_eq]
        calc
          N = r ^ k * M := hN_eq.symm
          _ = r ^ k * (3 ^ (M.factorization 3) *
                ∏ p ∈ M.primeFactors with p % 3 = 1, p ^ (M.factorization p)) := by
              rw [← ih_M]
          _ = 3 ^ (M.factorization 3) *
                (r ^ k * ∏ p ∈ M.primeFactors with p % 3 = 1, p ^ (M.factorization p)) := by ring

/-- Corollary 1: for every $n \ge 1$, the modified cubic identity
$\sigma^3(n) + x^3 - k^3 = (\sigma(n) + x - k)^2$ has a nontrivial positive solution $(k, x)$
if and only if $N = n^2 + n + 1$ is neither a prime nor three times a prime. -/
theorem exists_nontrivialPositiveSol_iff_ne_prime_and_ne_three_mul_prime {n : ℕ} (hn : 1 ≤ n) :
    (∃ k x : ℤ, IsNontrivialPositiveSol k x n) ↔
      ¬ (quadFormN n).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ quadFormN n = 3 * p := by
  rw [exists_nontrivialPositiveSol_iff_two_prime_factors_mod_three_eq_one]
  have hN_ge3 : 3 ≤ quadFormN n := by
    simp only [quadFormN_def]
    nlinarith
  have hv3_le : (quadFormN n).factorization 3 ≤ 1 := factorization_three_quadFormN_le_one n
  have hN_fac : quadFormN n =
      3 ^ ((quadFormN n).factorization 3) *
        ∏ p ∈ (quadFormN n).primeFactors with p % 3 = 1, p ^ ((quadFormN n).factorization p) :=
    eq_three_pow_mul_prod_mod_three_eq_one (quadFormN_pos n) fun p hp hdvd ↦
      prime_dvd_quadFormN hp hdvd
  generalize hN_eq_var : quadFormN n = N at hN_ge3 hv3_le hN_fac
  have hN_pos : 0 < N := by omega
  let S₁ := N.primeFactors.filter (fun p ↦ p % 3 = 1)
  have hpos_fac : ∀ p ∈ S₁, 1 ≤ N.factorization p := by
    intro p hp
    obtain ⟨hp_prime, hdvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    exact hp_prime.factorization_pos_of_dvd hN_pos.ne' hdvd
  constructor
  · intro hsum
    refine ⟨?_, ?_⟩
    · intro hN_prime
      have hcard_pf : N.primeFactors = {N} := hN_prime.primeFactors
      have hS1_sub : S₁ ⊆ {N} := by
        intro p hp
        rw [← hcard_pf]
        exact (Finset.mem_filter.mp hp).1
      have hsum_le1 : ∑ p ∈ S₁, N.factorization p ≤ 1 := by
        calc
          ∑ p ∈ S₁, N.factorization p ≤ ∑ p ∈ ({N} : Finset ℕ), N.factorization p :=
            Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun _ _ _ ↦ Nat.zero_le _
          _ = N.factorization N := by simp
          _ = 1 := hN_prime.factorization_self
      change 2 ≤ ∑ p ∈ S₁, N.factorization p at hsum
      omega
    · rintro ⟨p, hp_prime, hN_eq⟩
      have hp_ne3 : p ≠ 3 := by
        intro hp3
        subst hp3
        have hdvd9 : 3 ^ 2 ∣ N := ⟨1, by omega⟩
        have hv3_ge2 : 2 ≤ N.factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization hN_pos.ne').mp hdvd9
        omega
      have hfac_3p : N.factorization = (3 : ℕ).factorization + p.factorization := by
        rw [hN_eq]
        exact Nat.factorization_mul (by decide) hp_prime.ne_zero
      have hpf_3p : N.primeFactors = {3, p} := by
        rw [hN_eq, Nat.primeFactors_mul (by decide) hp_prime.ne_zero,
          Nat.prime_three.primeFactors, hp_prime.primeFactors]
        ext x
        simp [or_comm]
      have hS1_sub : S₁ ⊆ {p} := by
        intro q hq
        have hmem := (Finset.mem_filter.mp hq).1
        have hmod := (Finset.mem_filter.mp hq).2
        rw [hpf_3p] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl
        · omega
        · rfl
      have hsum_le1 : ∑ q ∈ S₁, N.factorization q ≤ 1 := by
        calc
          ∑ q ∈ S₁, N.factorization q ≤ ∑ q ∈ ({p} : Finset ℕ), N.factorization q :=
            Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun _ _ _ ↦ Nat.zero_le _
          _ = N.factorization p := by simp
          _ = 1 := by
            have h3p0 : (3 : ℕ).factorization p = 0 := by
              simp [Nat.prime_three.factorization, hp_ne3.symm]
            rw [hfac_3p, Finsupp.add_apply, h3p0, hp_prime.factorization_self, zero_add]
      change 2 ≤ ∑ q ∈ S₁, N.factorization q at hsum
      omega
  · rintro ⟨hnot_prime, hnot_3p⟩
    by_contra hlt
    push Not at hlt
    change ∑ p ∈ S₁, N.factorization p < 2 at hlt
    have hcard_le1 : S₁.card ≤ 1 := by
      by_contra hgt
      obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S₁.card)
      have hle : ∑ p ∈ t, N.factorization p ≤ ∑ p ∈ S₁, N.factorization p :=
        Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ Nat.zero_le _
      have h1 : ∑ _p ∈ t, 1 ≤ ∑ p ∈ t, N.factorization p :=
        Finset.sum_le_sum fun p hp ↦ hpos_fac p (hts hp)
      simp [ht2] at h1
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      change N = 3 ^ (N.factorization 3) * ∏ p ∈ S₁, p ^ (N.factorization p) at hN_fac
      rw [h0, Finset.prod_empty, mul_one] at hN_fac
      have hv3_cases : N.factorization 3 = 0 ∨ N.factorization 3 = 1 := by omega
      rcases hv3_cases with hv0 | hv1
      · rw [hv0, pow_zero] at hN_fac
        omega
      · rw [hv1, pow_one] at hN_fac
        exact hnot_prime (hN_fac ▸ Nat.prime_three)
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ S₁ := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp_mem).1).1
      have hep_ge1 : 1 ≤ N.factorization p := hpos_fac p hp_mem
      have hep_le1 : N.factorization p ≤ 1 := by
        have hsum_eq : ∑ q ∈ S₁, N.factorization q = N.factorization p := by
          rw [hp_eq, Finset.sum_singleton]
        omega
      have hep1 : N.factorization p = 1 := by omega
      change N = 3 ^ (N.factorization 3) * ∏ p ∈ S₁, p ^ (N.factorization p) at hN_fac
      rw [hp_eq, Finset.prod_singleton, hep1, pow_one] at hN_fac
      have hv3_cases : N.factorization 3 = 0 ∨ N.factorization 3 = 1 := by omega
      rcases hv3_cases with hv0 | hv1
      · rw [hv0, pow_zero, one_mul] at hN_fac
        exact hnot_prime (hN_fac ▸ hp_prime)
      · rw [hv1, pow_one] at hN_fac
        exact hnot_3p ⟨p, hp_prime, hN_fac⟩

/-- Disproof of the prime-and-$3p$ characterization without the hypothesis $1 \le n$: at $n = 0$,
$0^2 + 0 + 1 = 1$ is neither prime nor $3p$, yet no nontrivial positive solution exists. -/
theorem not_literal_corollary_without_one_le :
    ¬ ∀ n : ℕ,
      ((∃ k x : ℤ, IsNontrivialPositiveSol k x n) ↔
        ¬ (quadFormN n).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ quadFormN n = 3 * p) := by
  intro h
  obtain ⟨hnp, hne3p, hnosol⟩ := counterexample_zero_corollary
  exact hnosol ((h 0).mpr ⟨hnp, fun ⟨p, _, hp⟩ ↦ hne3p p hp⟩)

end Papers.arxiv_2508_14937
