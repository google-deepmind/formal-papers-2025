module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16233.PowerDivisor

import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2501_16233.LowerBound
import Papers.arxiv_2501_16233.UpperBound

/-!
# Synthesis of Upper and Lower Bounds and Exact Formulas for $D(n)$ and $\mathrm{Pow}(G)$

This module combines the upper bounds of `Papers.arxiv_2501_16233.UpperBound`, the lower bounds
of `Papers.arxiv_2501_16233.LowerBound`, and the power-graph and divisor-graph reductions of
`Papers.arxiv_2501_16233.PowerDivisor` for L. Sunil Chandran and Jinia Ghosh,
*"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)):

1. Exact evaluations $\mathrm{box}(\mathrm{TC}(H_s)) = \mathrm{box}(\mathrm{TC}^*(H_s)) =
   \mathrm{cub}(\mathrm{TC}(H_s)) = \mathrm{cub}(\mathrm{TC}^*(H_s)) = s - 1$ for all
   $s \in \mathbb{N}$;
2. Exact evaluations of $\mathrm{box}(\mathrm{TCC}(m))$ and $\mathrm{cub}(\mathrm{TCC}(m))$ for
   $d \in \{1, 2, 3\}$ and the general exact prefix-sum formula
   $\mathrm{box}(\mathrm{TCC}(m)) = \mathrm{cub}(\mathrm{TCC}(m)) = \sum_{i=1}^{d-1} m_i$ for all
   $d \ge 2$ and monotone $m : \mathrm{Fin}\,d \to \mathbb{N}$;
3. Transported upper bounds, squarefree exact formulas ($= d - 1$), and prime-power exact formulas
   for divisor graphs $D(\prod_{i=1}^d p_i^{m_i})$ and power graphs $\mathrm{Pow}(G)$ of finite
   cyclic groups of order $\prod_{i=1}^d p_i^{m_i}$;
4. Concrete exact witnesses on $\mathrm{TCC}(2, 3, 5, 7)$, $D(360)$,
   $\mathrm{Pow}(\mathbb{Z}_{360})$, and $\mathrm{Pow}(\mathbb{Z}_{210})$.

## Main declarations

- **Hypercube exact formulas and cubicity truncation invariance**:
  `Papers.arxiv_2501_16233.boxicity_tcTruncHypercube_eq`,
  `Papers.arxiv_2501_16233.boxicity_tcHypercube_eq`,
  `Papers.arxiv_2501_16233.cubicity_tcTruncHypercube_eq`,
  `Papers.arxiv_2501_16233.cubicity_tcHypercube_eq`,
  `Papers.arxiv_2501_16233.cubicity_tcHypercube_eq_cubicity_tcTruncHypercube`.
- **Exact formulas for $\mathrm{TCC}(m_1, \dots, m_d)$**:
  `Papers.arxiv_2501_16233.corollary_two_exact_one`,
  `Papers.arxiv_2501_16233.corollary_two_exact_one_singleton`,
  `Papers.arxiv_2501_16233.corollary_two_exact_two`,
  `Papers.arxiv_2501_16233.corollary_two_exact_three`,
  `Papers.arxiv_2501_16233.boxicity_tccGraph_eq_sum_init`,
  `Papers.arxiv_2501_16233.cubicity_tccGraph_eq_sum_init`.
- **Upper bounds and exact formulas for $D(n)$ and $\mathrm{Pow}(G)$**:
  `Papers.arxiv_2501_16233.theorem_one_upper_bound_divisorGraph`,
  `Papers.arxiv_2501_16233.theorem_one_upper_bound_powerGraph`,
  `Papers.arxiv_2501_16233.corollary_one_hypercube_divisorGraph`,
  `Papers.arxiv_2501_16233.corollary_one_hypercube_powerGraph`,
  `Papers.arxiv_2501_16233.boxicity_divisorGraph_prod_primes_eq_sub_one`,
  `Papers.arxiv_2501_16233.cubicity_divisorGraph_prod_primes_eq_sub_one`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_prod_primes_eq_sub_one`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_prod_primes_eq_sub_one`,
  `Papers.arxiv_2501_16233.boxicity_divisorGraph_eq_sum_init`,
  `Papers.arxiv_2501_16233.cubicity_divisorGraph_eq_sum_init`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_eq_sum_init`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_eq_sum_init`,
  `Papers.arxiv_2501_16233.corollary_two_exact_one_divisorGraph`,
  `Papers.arxiv_2501_16233.corollary_two_exact_one_powerGraph`,
  `Papers.arxiv_2501_16233.corollary_two_exact_two_divisorGraph`,
  `Papers.arxiv_2501_16233.corollary_two_exact_two_powerGraph`,
  `Papers.arxiv_2501_16233.corollary_two_exact_three_divisorGraph`,
  `Papers.arxiv_2501_16233.corollary_two_exact_three_powerGraph`.
- **Joint intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2501_16233.boxicity_tccGraph_two_three_five_seven`,
  `Papers.arxiv_2501_16233.cubicity_tccGraph_two_three_five_seven`,
  `Papers.arxiv_2501_16233.boxicity_divisorGraph_360_eq_three`,
  `Papers.arxiv_2501_16233.cubicity_divisorGraph_360_eq_three`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_zmod_360_eq_three`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_360_eq_three`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_zmod_210_eq_three`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_210_eq_three`.

## Source correspondence

Anchored to `main.tex` (Abstract lines 179–180, Section 1.4 lines
307–309, and Section 1.7 lines 419–430 and 466–471):
- Truncated hypercube observation (lines 307–309):
  `boxicity_tcTruncHypercube_eq`, `boxicity_tcHypercube_eq`, `cubicity_tcTruncHypercube_eq`,
  `cubicity_tcHypercube_eq`, `cubicity_tcHypercube_eq_cubicity_tcTruncHypercube`.
- `\label{corollary: exact boxicity}` (lines 466–471) and exact prefix-sum formula:
  `corollary_two_exact_one`, `corollary_two_exact_one_singleton`, `corollary_two_exact_two`,
  `corollary_two_exact_three`, `boxicity_tccGraph_eq_sum_init`, `cubicity_tccGraph_eq_sum_init`.
- `\label{upper bound}`, and `\label{corollary: exact boxicity}` transported
  to $D(n)$ and $\mathrm{Pow}(G)$ (lines 179–180, 419–429, 466–471):
  `theorem_one_upper_bound_divisorGraph`, `theorem_one_upper_bound_powerGraph`,
  `corollary_one_hypercube_divisorGraph`, `corollary_one_hypercube_powerGraph`,
  `boxicity_divisorGraph_prod_primes_eq_sub_one`, `cubicity_divisorGraph_prod_primes_eq_sub_one`,
  `boxicity_powerGraph_prod_primes_eq_sub_one`, `cubicity_powerGraph_prod_primes_eq_sub_one`,
  `boxicity_divisorGraph_eq_sum_init`, `cubicity_divisorGraph_eq_sum_init`,
  `boxicity_powerGraph_eq_sum_init`, `cubicity_powerGraph_eq_sum_init`,
  `corollary_two_exact_one_divisorGraph`, `corollary_two_exact_one_powerGraph`,
  `corollary_two_exact_two_divisorGraph`, `corollary_two_exact_two_powerGraph`,
  `corollary_two_exact_three_divisorGraph`, `corollary_two_exact_three_powerGraph`.

## Formalization Notes

1. **Exact cubicity equality $\mathrm{cub}(\mathrm{TC}(H_s)) = \mathrm{cub}(\mathrm{TC}^*(H_s))$
   (lines 305–309)**: Although adjoining universal vertices does not preserve cubicity for
   arbitrary graphs (`cubicity_claw_ne_cubicity_bot_fin_three` in `UpperBound.lean`), the specific
   hypercube identity $\mathrm{cub}(\mathrm{TC}(H_s)) = \mathrm{cub}(\mathrm{TC}^*(H_s))$ holds for
   every $s \in \mathbb{N}$ because both graphs have exact boxicity and cubicity $s - 1$
   (`cubicity_tcHypercube_eq`, `cubicity_tcTruncHypercube_eq`,
   `cubicity_tcHypercube_eq_cubicity_tcTruncHypercube`).
-/

@[expose] public section

open Papers.arxiv_2501_16233

/-! ### Exact hypercube formulas and cubicity truncation invariance -/

/-- For every `s : ℕ`, the truncated hypercube comparability graph $\mathrm{TC}^*(H_s)$ has exact
boxicity `s - 1`. -/
theorem Papers.arxiv_2501_16233.boxicity_tcTruncHypercube_eq (s : ℕ) :
    boxicity (tcTruncHypercube s) = s - 1 := by
  have h1 := sub_one_le_boxicity_tcTruncHypercube s
  have h2 := boxicity_le_cubicity (tcTruncHypercube s)
  have h3 := cubicity_le_of_embedding (tcTruncHypercubeEmbedding s)
  have h4 := (corollary_one_hypercube s).2
  omega

/-- For every `s : ℕ`, the hypercube comparability graph $\mathrm{TC}(H_s)$ has exact boxicity
`s - 1`. -/
theorem Papers.arxiv_2501_16233.boxicity_tcHypercube_eq (s : ℕ) :
    boxicity (tcHypercube s) = s - 1 := by
  rw [boxicity_tcHypercube_eq_boxicity_tcTruncHypercube, boxicity_tcTruncHypercube_eq]

/-- For every `s : ℕ`, the truncated hypercube comparability graph $\mathrm{TC}^*(H_s)$ has exact
cubicity `s - 1`. -/
theorem Papers.arxiv_2501_16233.cubicity_tcTruncHypercube_eq (s : ℕ) :
    cubicity (tcTruncHypercube s) = s - 1 := by
  have h1 := sub_one_le_boxicity_tcTruncHypercube s
  have h2 := boxicity_le_cubicity (tcTruncHypercube s)
  have h3 := cubicity_le_of_embedding (tcTruncHypercubeEmbedding s)
  have h4 := (corollary_one_hypercube s).2
  omega

/-- For every `s : ℕ`, the hypercube comparability graph $\mathrm{TC}(H_s)$ has exact cubicity
`s - 1`. -/
theorem Papers.arxiv_2501_16233.cubicity_tcHypercube_eq (s : ℕ) :
    cubicity (tcHypercube s) = s - 1 := by
  have h1 := sub_one_le_boxicity_tcHypercube s
  have h2 := (corollary_one_hypercube s).1
  have h3 := (corollary_one_hypercube s).2
  omega

/-- Removing the universal vertices $\mathbf{0}$ and $\mathbf{1}$ from $\mathrm{TC}(H_s)$ preserves
cubicity: $\mathrm{cub}(\mathrm{TC}(H_s)) = \mathrm{cub}(\mathrm{TC}^*(H_s))$ for all `s : ℕ`. -/
theorem Papers.arxiv_2501_16233.cubicity_tcHypercube_eq_cubicity_tcTruncHypercube (s : ℕ) :
    cubicity (tcHypercube s) = cubicity (tcTruncHypercube s) := by
  rw [cubicity_tcHypercube_eq, cubicity_tcTruncHypercube_eq]

/-! ### Corollary 2 (`d = 1, 2, 3`) and general exact formula for $\mathrm{TCC}(m_1, \dots, m_d)$ -/

/-- Exact boxicity and cubicity of $\mathrm{TCC}(m_1)$ (`d = 1`): for every `m : Fin 1 → ℕ`,
`boxicity (tccGraph m) = 0` and `cubicity (tccGraph m) = 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_one (m : Fin 1 → ℕ) :
    boxicity (tccGraph m) = 0 ∧ cubicity (tccGraph m) = 0 :=
  ⟨boxicity_tccGraph_eq_zero_of_le_one le_rfl m, cubicity_tccGraph_eq_zero_of_le_one le_rfl m⟩

/-- Singleton-vector specialization of `corollary_two_exact_one`: for every `m₁ : ℕ`,
`boxicity (tccGraph ![m₁]) = 0` and `cubicity (tccGraph ![m₁]) = 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_one_singleton (m₁ : ℕ) :
    boxicity (tccGraph ![m₁]) = 0 ∧ cubicity (tccGraph ![m₁]) = 0 :=
  corollary_two_exact_one ![m₁]

/-- Exact boxicity and cubicity of $\mathrm{TCC}(m_1, m_2)$ (`d = 2`): for monotone
`m : Fin 2 → ℕ`, `boxicity (tccGraph m) = m 0` and `cubicity (tccGraph m) = m 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_two {m : Fin 2 → ℕ} (hm : Monotone m) :
    boxicity (tccGraph m) = m 0 ∧ cubicity (tccGraph m) = m 0 := by
  have hlow := theorem_two_lower_bound_two hm
  have hup := theorem_one_upper_bound (by decide : 2 ≤ 2) m
  have hsum : (∑ i : Fin (2 - 1), m ⟨i.1, by omega⟩) = m 0 := by simp
  rw [hsum] at hup
  omega

/-- Exact boxicity and cubicity of $\mathrm{TCC}(m_1, m_2, m_3)$ (`d = 3`): for monotone
`m : Fin 3 → ℕ`, `boxicity (tccGraph m) = m 0 + m 1` and `cubicity (tccGraph m) = m 0 + m 1`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_three {m : Fin 3 → ℕ} (hm : Monotone m) :
    boxicity (tccGraph m) = m 0 + m 1 ∧ cubicity (tccGraph m) = m 0 + m 1 := by
  have hlow := theorem_two_lower_bound_odd (by decide : 3 ≤ 3) ⟨1, rfl⟩ hm
  have hup := theorem_one_upper_bound (by decide : 2 ≤ 3) m
  have hlow_eq :
      (∑ k : Fin ((3 - 1) / 2), m ⟨2 * k.1, by omega⟩) + m ⟨3 - 2, by omega⟩ = m 0 + m 1 := by
    simp
  have hup_eq : (∑ i : Fin (3 - 1), m ⟨i.1, by omega⟩) = m 0 + m 1 := Fin.sum_univ_two _
  rw [hlow_eq] at hlow
  rw [hup_eq] at hup
  omega

/-- Exact prefix-sum formula for boxicity: for `2 ≤ d` and monotone `m : Fin d → ℕ`,
$$\mathrm{box}(\mathrm{TCC}(m_1, \dots, m_d)) = \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.boxicity_tccGraph_eq_sum_init {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    boxicity (tccGraph m) = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  have hlow := sum_init_le_boxicity_tccGraph hd hm
  have hup := theorem_one_upper_bound hd m
  omega

/-- Exact prefix-sum formula for cubicity: for `2 ≤ d` and monotone `m : Fin d → ℕ`,
$$\mathrm{cub}(\mathrm{TCC}(m_1, \dots, m_d)) = \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.cubicity_tccGraph_eq_sum_init {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    cubicity (tccGraph m) = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  have hlow := sum_init_le_boxicity_tccGraph hd hm
  have hup := theorem_one_upper_bound hd m
  omega

/-! ### Upper bounds and exact formulas for divisor graphs $D(n)$ and cyclic power graphs -/

/-- Upper bound on the boxicity and cubicity of the divisor graph $D(\prod_{i=1}^d p_i^{m_i})$ for
`2 ≤ d`, pairwise distinct primes `p : Fin d → ℕ`, and any exponents `m : Fin d → ℕ`:
$$\mathrm{box}(D(n)) \le \mathrm{cub}(D(n)) \le \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.theorem_one_upper_bound_divisorGraph {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (m : Fin d → ℕ) :
    boxicity (divisorGraph (∏ i, p i ^ m i)) ≤
      cubicity (divisorGraph (∏ i, p i ^ m i)) ∧
      cubicity (divisorGraph (∏ i, p i ^ m i)) ≤
        ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact theorem_one_upper_bound hd m

/-- Upper bound on the boxicity and cubicity of `Group.powerGraph G` for any finite cyclic group
`G` of order `Nat.card G = ∏ i : Fin d, p i ^ m i` with `2 ≤ d` and pairwise distinct primes `p`:
$$\mathrm{box}(\mathrm{Pow}(G)) \le \mathrm{cub}(\mathrm{Pow}(G)) \le \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.theorem_one_upper_bound_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 2 ≤ d)
    {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) ∧
      cubicity (Group.powerGraph G) ≤ ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact theorem_one_upper_bound hd m

/-- Squarefree upper bound on `divisorGraph (∏ i, p i)` for pairwise distinct primes
`p : Fin d → ℕ`:
$$\mathrm{box}(D(\textstyle\prod_i p_i)) \le \mathrm{cub}(D(\textstyle\prod_i p_i)) \le d - 1.$$ -/
theorem Papers.arxiv_2501_16233.corollary_one_hypercube_divisorGraph
    {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    boxicity (divisorGraph (∏ i, p i)) ≤ cubicity (divisorGraph (∏ i, p i)) ∧
      cubicity (divisorGraph (∏ i, p i)) ≤ d - 1 := by
  rw [boxicity_divisorGraph_prod_primes_eq hp hinj, cubicity_divisorGraph_prod_primes_eq hp hinj]
  exact corollary_one_hypercube d

/-- Squarefree upper bound on `Group.powerGraph G` for any finite cyclic group `G` of squarefree
order `Nat.card G = ∏ i : Fin d, p i` with pairwise distinct primes `p`:
$$\mathrm{box}(\mathrm{Pow}(G)) \le \mathrm{cub}(\mathrm{Pow}(G)) \le d - 1.$$ -/
theorem Papers.arxiv_2501_16233.corollary_one_hypercube_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) ∧
      cubicity (Group.powerGraph G) ≤ d - 1 := by
  rw [boxicity_powerGraph_eq_boxicity_tcHypercube hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tcHypercube hp hinj hcard]
  exact corollary_one_hypercube d

/-- Exact boxicity `d - 1` of the squarefree divisor graph `divisorGraph (∏ i, p i)` for pairwise
distinct primes `p : Fin d → ℕ`. -/
theorem Papers.arxiv_2501_16233.boxicity_divisorGraph_prod_primes_eq_sub_one
    {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    boxicity (divisorGraph (∏ i, p i)) = d - 1 := by
  rw [boxicity_divisorGraph_prod_primes_eq hp hinj, boxicity_tcHypercube_eq]

/-- Exact cubicity `d - 1` of the squarefree divisor graph `divisorGraph (∏ i, p i)` for pairwise
distinct primes `p : Fin d → ℕ`. -/
theorem Papers.arxiv_2501_16233.cubicity_divisorGraph_prod_primes_eq_sub_one
    {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    cubicity (divisorGraph (∏ i, p i)) = d - 1 := by
  rw [cubicity_divisorGraph_prod_primes_eq hp hinj, cubicity_tcHypercube_eq]

/-- Exact boxicity `d - 1` of `Group.powerGraph G` for any finite cyclic group `G` of squarefree
order `Nat.card G = ∏ i : Fin d, p i` with pairwise distinct primes `p`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_prod_primes_eq_sub_one
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    boxicity (Group.powerGraph G) = d - 1 := by
  rw [boxicity_powerGraph_eq_boxicity_tcHypercube hp hinj hcard, boxicity_tcHypercube_eq]

/-- Exact cubicity `d - 1` of `Group.powerGraph G` for any finite cyclic group `G` of squarefree
order `Nat.card G = ∏ i : Fin d, p i` with pairwise distinct primes `p`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_prod_primes_eq_sub_one
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    cubicity (Group.powerGraph G) = d - 1 := by
  rw [cubicity_powerGraph_eq_cubicity_tcHypercube hp hinj hcard, cubicity_tcHypercube_eq]

/-- Exact prefix-sum formula for the boxicity of `divisorGraph (∏ i, p i ^ m i)` when `2 ≤ d`,
`p : Fin d → ℕ` are pairwise distinct primes, and `m : Fin d → ℕ` is monotone:
$$\mathrm{box}(D(\textstyle\prod_{i=1}^d p_i^{m_i})) = \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.boxicity_divisorGraph_eq_sum_init
    {d : ℕ} (hd : 2 ≤ d) {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hm : Monotone m) :
    boxicity (divisorGraph (∏ i, p i ^ m i)) = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact boxicity_tccGraph_eq_sum_init hd hm

/-- Exact prefix-sum formula for the cubicity of `divisorGraph (∏ i, p i ^ m i)` when `2 ≤ d`,
`p : Fin d → ℕ` are pairwise distinct primes, and `m : Fin d → ℕ` is monotone:
$$\mathrm{cub}(D(\textstyle\prod_{i=1}^d p_i^{m_i})) = \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.cubicity_divisorGraph_eq_sum_init
    {d : ℕ} (hd : 2 ≤ d) {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hm : Monotone m) :
    cubicity (divisorGraph (∏ i, p i ^ m i)) = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  rw [cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact cubicity_tccGraph_eq_sum_init hd hm

/-- Exact prefix-sum formula for the boxicity of `Group.powerGraph G` for any finite cyclic group
`G` of order `Nat.card G = ∏ i : Fin d, p i ^ m i` with `2 ≤ d`, pairwise distinct primes `p`, and
monotone exponents `m`:
$$\mathrm{box}(\mathrm{Pow}(G)) = \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_eq_sum_init
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 2 ≤ d)
    {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : Monotone m) (hcard : Nat.card G = ∏ i, p i ^ m i) :
    boxicity (Group.powerGraph G) = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard]
  exact boxicity_tccGraph_eq_sum_init hd hm

/-- Exact prefix-sum formula for the cubicity of `Group.powerGraph G` for any finite cyclic group
`G` of order `Nat.card G = ∏ i : Fin d, p i ^ m i` with `2 ≤ d`, pairwise distinct primes `p`, and
monotone exponents `m`:
$$\mathrm{cub}(\mathrm{Pow}(G)) = \sum_{i=1}^{d-1} m_i.$$ -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_eq_sum_init
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 2 ≤ d)
    {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : Monotone m) (hcard : Nat.card G = ∏ i, p i ^ m i) :
    cubicity (Group.powerGraph G) = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  rw [cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact cubicity_tccGraph_eq_sum_init hd hm

/-- Prime-power (`d = 1`) exact evaluation for `divisorGraph (p ^ m)`: for any prime `p` and
`m : ℕ`, `boxicity (divisorGraph (p ^ m)) = 0` and `cubicity (divisorGraph (p ^ m)) = 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_one_divisorGraph
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    boxicity (divisorGraph (p ^ m)) = 0 ∧ cubicity (divisorGraph (p ^ m)) = 0 := by
  have hp1 : ∀ i : Fin 1, ((![p] : Fin 1 → ℕ) i).Prime := fun i ↦ by
    rw [Fin.eq_zero i]; exact hp
  have hinj1 : Function.Injective (![p] : Fin 1 → ℕ) := fun i j _ ↦ Subsingleton.elim i j
  have hprod : (∏ i : Fin 1, (![p] : Fin 1 → ℕ) i ^ (![m] : Fin 1 → ℕ) i) = p ^ m := by simp
  rw [← hprod, boxicity_divisorGraph_prod_prime_pow_eq hp1 hinj1,
    cubicity_divisorGraph_prod_prime_pow_eq hp1 hinj1]
  exact corollary_two_exact_one ![m]

/-- Prime-power (`d = 1`) exact evaluation for `Group.powerGraph G`: for any finite cyclic group
`G` of order `Nat.card G = p ^ m` with `p` prime, `boxicity (Group.powerGraph G) = 0` and
`cubicity (Group.powerGraph G) = 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_one_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p : ℕ} (hp : p.Prime) {m : ℕ}
    (hcard : Nat.card G = p ^ m) :
    boxicity (Group.powerGraph G) = 0 ∧ cubicity (Group.powerGraph G) = 0 := by
  rw [boxicity_powerGraph_eq_boxicity_divisorGraph_of_card_eq hcard,
    cubicity_powerGraph_eq_cubicity_divisorGraph_of_card_eq hcard]
  exact corollary_two_exact_one_divisorGraph hp m

/-- Two-prime (`d = 2`) exact evaluation for `divisorGraph (∏ i, p i ^ m i)`: for distinct primes
`p : Fin 2 → ℕ` and monotone `m : Fin 2 → ℕ`, both boxicity and cubicity equal `m 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_two_divisorGraph
    {p m : Fin 2 → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m) :
    boxicity (divisorGraph (∏ i, p i ^ m i)) = m 0 ∧
      cubicity (divisorGraph (∏ i, p i ^ m i)) = m 0 := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact corollary_two_exact_two hm

/-- Two-prime (`d = 2`) exact evaluation for `Group.powerGraph G`: for any finite cyclic group `G`
of order `Nat.card G = ∏ i : Fin 2, p i ^ m i` with distinct primes `p` and monotone `m`, both
boxicity and cubicity equal `m 0`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_two_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p m : Fin 2 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    boxicity (Group.powerGraph G) = m 0 ∧ cubicity (Group.powerGraph G) = m 0 := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact corollary_two_exact_two hm

/-- Three-prime (`d = 3`) exact evaluation for `divisorGraph (∏ i, p i ^ m i)`: for pairwise
distinct primes `p : Fin 3 → ℕ` and monotone `m : Fin 3 → ℕ`, both boxicity and cubicity equal
`m 0 + m 1`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_three_divisorGraph
    {p m : Fin 3 → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m) :
    boxicity (divisorGraph (∏ i, p i ^ m i)) = m 0 + m 1 ∧
      cubicity (divisorGraph (∏ i, p i ^ m i)) = m 0 + m 1 := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact corollary_two_exact_three hm

/-- Three-prime (`d = 3`) exact evaluation for `Group.powerGraph G`: for any finite cyclic group
`G` of order `Nat.card G = ∏ i : Fin 3, p i ^ m i` with pairwise distinct primes `p` and monotone
`m`, both boxicity and cubicity equal `m 0 + m 1`. -/
theorem Papers.arxiv_2501_16233.corollary_two_exact_three_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p m : Fin 3 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    boxicity (Group.powerGraph G) = m 0 + m 1 ∧
      cubicity (Group.powerGraph G) = m 0 + m 1 := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact corollary_two_exact_three hm

/-! ### Joint intended-domain non-vacuity witnesses -/

private lemma monotone_two_three_five_seven : Monotone (![2, 3, 5, 7] : Fin 4 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Joint benchmark witness on `m = ![2, 3, 5, 7]` (`d = 4`):
`boxicity (tccGraph ![2, 3, 5, 7]) = 2 + 3 + 5 = 10`. -/
theorem Papers.arxiv_2501_16233.boxicity_tccGraph_two_three_five_seven :
    boxicity (tccGraph ![2, 3, 5, 7]) = 10 := by
  rw [boxicity_tccGraph_eq_sum_init (by decide : 2 ≤ 4) monotone_two_three_five_seven]
  decide

/-- Joint benchmark witness on `m = ![2, 3, 5, 7]` (`d = 4`):
`cubicity (tccGraph ![2, 3, 5, 7]) = 2 + 3 + 5 = 10`. -/
theorem Papers.arxiv_2501_16233.cubicity_tccGraph_two_three_five_seven :
    cubicity (tccGraph ![2, 3, 5, 7]) = 10 := by
  rw [cubicity_tccGraph_eq_sum_init (by decide : 2 ≤ 4) monotone_two_three_five_seven]
  decide

private lemma prime_five_three_two_main :
    ∀ i : Fin 3, ((![5, 3, 2] : Fin 3 → ℕ) i).Prime := by
  intro i; fin_cases i <;> norm_num

private lemma injective_five_three_two_main :
    Function.Injective (![5, 3, 2] : Fin 3 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma monotone_one_two_three_main :
    Monotone (![1, 2, 3] : Fin 3 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma prod_five_three_two_eq_360_main :
    (∏ i : Fin 3, (![5, 3, 2] : Fin 3 → ℕ) i ^ (![1, 2, 3] : Fin 3 → ℕ) i) = 360 := by
  rw [Fin.prod_univ_three]
  norm_num

/-- Exact boxicity witness on `divisorGraph 360` (`360 = 5 ^ 1 * 3 ^ 2 * 2 ^ 3`):
`boxicity (divisorGraph 360) = 1 + 2 = 3`. -/
theorem Papers.arxiv_2501_16233.boxicity_divisorGraph_360_eq_three :
    boxicity (divisorGraph 360) = 3 := by
  rw [← prod_five_three_two_eq_360_main]
  exact (corollary_two_exact_three_divisorGraph prime_five_three_two_main
    injective_five_three_two_main monotone_one_two_three_main).1

/-- Exact cubicity witness on `divisorGraph 360` (`360 = 5 ^ 1 * 3 ^ 2 * 2 ^ 3`):
`cubicity (divisorGraph 360) = 1 + 2 = 3`. -/
theorem Papers.arxiv_2501_16233.cubicity_divisorGraph_360_eq_three :
    cubicity (divisorGraph 360) = 3 := by
  rw [← prod_five_three_two_eq_360_main]
  exact (corollary_two_exact_three_divisorGraph prime_five_three_two_main
    injective_five_three_two_main monotone_one_two_three_main).2

/-- Exact boxicity witness on the power graph of the cyclic group of order `360`:
`boxicity (Group.powerGraph (Multiplicative (ZMod 360))) = 3`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_zmod_360_eq_three :
    boxicity (Group.powerGraph (Multiplicative (ZMod 360))) = 3 := by
  rw [boxicity_powerGraph_zmod_eq_boxicity_divisorGraph 360]
  exact boxicity_divisorGraph_360_eq_three

/-- Exact cubicity witness on the power graph of the cyclic group of order `360`:
`cubicity (Group.powerGraph (Multiplicative (ZMod 360))) = 3`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_360_eq_three :
    cubicity (Group.powerGraph (Multiplicative (ZMod 360))) = 3 := by
  rw [cubicity_powerGraph_zmod_eq_cubicity_divisorGraph 360]
  exact cubicity_divisorGraph_360_eq_three

private lemma prime_two_three_five_seven :
    ∀ i : Fin 4, ((![2, 3, 5, 7] : Fin 4 → ℕ) i).Prime := by
  intro i; fin_cases i <;> norm_num

private lemma injective_two_three_five_seven :
    Function.Injective (![2, 3, 5, 7] : Fin 4 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma card_zmod_210_eq_prod :
    Nat.card (Multiplicative (ZMod 210)) = ∏ i : Fin 4, (![2, 3, 5, 7] : Fin 4 → ℕ) i := by
  rw [natCard_multiplicative_zmod 210, Fin.prod_univ_four]
  norm_num

/-- Squarefree `d = 4` exact boxicity witness on `Multiplicative (ZMod 210)`
(`210 = 2 * 3 * 5 * 7`): `boxicity (Group.powerGraph (Multiplicative (ZMod 210))) = 4 - 1 = 3`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_zmod_210_eq_three :
    boxicity (Group.powerGraph (Multiplicative (ZMod 210))) = 3 :=
  boxicity_powerGraph_prod_primes_eq_sub_one prime_two_three_five_seven
    injective_two_three_five_seven card_zmod_210_eq_prod

/-- Squarefree `d = 4` exact cubicity witness on `Multiplicative (ZMod 210)`
(`210 = 2 * 3 * 5 * 7`): `cubicity (Group.powerGraph (Multiplicative (ZMod 210))) = 4 - 1 = 3`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_210_eq_three :
    cubicity (Group.powerGraph (Multiplicative (ZMod 210))) = 3 :=
  cubicity_powerGraph_prod_primes_eq_sub_one prime_two_three_five_seven
    injective_two_three_five_seven card_zmod_210_eq_prod

end
