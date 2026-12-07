module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17571.Examples

/-!
# Rank Equivalence Examples for Skew Trinomial Codes over Binary Extensions

This module formalizes the rank-equivalence analysis of skew $(\ell, \sigma)$-trinomial codes over
binary extensions $\mathbb{F}_{2^s}$ with $\sigma = \tau^r$ and fixed subfield
$\mathbb{F}_{2^s}^\sigma = \mathbb{F}_{2^{\gcd(r, s)}}$ from Section 5.2 of Hassan Ou-azzou,
Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite
Fields* (`arXiv:2507.17571v2`), instantiated directly on `GaloisField 2 s`, `fixedSubfield`, and
`rankTrinomialSubgroup`.

## Main declarations

- `exampleFixedRankClassFormula`,
  `card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField`: fixed-subfield rank trinomial
  class-count formula and quotient cardinality over `GaloisField p s`.
- `example5_4_fixed_F2`, `example5_4_coprime`, `example5_4_case3a_count_unconditional`,
  `example5_4_multiple`, `example5_4_galoisField_quotient_counts`: closed-form class counts over
  $\mathbb{F}_{2^s}$ across $\gcd(r, s) = 1$, $\gcd(n, 2^l - 1) = 1$, and $2^l - 1 \mid n$.
- `example5_4_galoisField_reps`: unique coset representative families on `GaloisField 2 s` for
  $\gcd(r, s) = 1$, for $\gcd(n, 2^l - 1) = \gcd(n - \ell, 2^l - 1) = 1$, and for
  $2^l - 1 \mid n$ with $\gcd(n - \ell, 2^l - 1) = 1$.
- `example5_4_case2_counterexample`, `example5_4_case3a_counterexample`,
  `example5_4_case3b_d_ell_counterexample`, `example5_4_case3b_counterexample`: genuine
  `GaloisField` counterexamples refuting the unadjusted parity and representative claims.

## Source correspondence

- Section 5.2, Example 5.4 (`Version_2.tex:2242-2284`): `exampleFixedRankClassFormula`,
  `card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField`, `example5_4_fixed_F2`,
  `example5_4_coprime`, `example5_4_case3a_count_unconditional`, `example5_4_multiple`,
  `example5_4_galoisField_quotient_counts`, `example5_4_galoisField_reps`.

## Formalization Notes

- Example 5.4(2) (`Version_2.tex:2254-2262`): even $n, \ell$ do not imply $\gcd(n, 2^l - 1) = 1$ or
  $\gcd(n - \ell, 2^l - 1) = 1$, and the representative family $x^n - x^\ell - \xi^{h n'}$ omits
  non-unit $x^\ell$-scalings (`example5_4_case2_counterexample` on `GaloisField 2 4`).
- Example 5.4(3)(a) (`Version_2.tex:2267-2273`): odd $n, \ell$ with $\gcd(n, 2^l - 1) = 1$ make
  $n - \ell$ even rather than coprime to $2^l - 1$ (`n = 7, \ell = 1` gives $d_\ell = 3 \ne 1$ and
  $d = 1 \ne 3$), and even when $d_0 = d_\ell = 1$ (`n = 5, \ell = 3`), $(1, \xi)$ is not
  rank-equivalent to $(\xi^{5 h}, 1)$ (`example5_4_case3a_counterexample` on `GaloisField 2 4`).
- Example 5.4(3)(b) (`Version_2.tex:2274-2281`): "if $2^l - 1$ is a multiple of $n$" yields
  $d_0 = n$ rather than $2^l - 1$ when $n < 2^l - 1$ (`example5_4_case3b_counterexample` on
  `GaloisField 2 8`), and even under the intended divisibility $2^l - 1 \mid n$ with odd $n, \ell$,
  $d_\ell = \gcd(n - \ell, 2^l - 1)$ need not equal $1$ (`n = 9, \ell = 3` gives $d_\ell = 3$ and
  quotient cardinality $225 \ne 75$ in `example5_4_case3b_d_ell_counterexample` on
  `GaloisField 2 4`). The sharp repaired representative families are proved in
  `example5_4_galoisField_reps`.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-- Closed-form arithmetic expression for the number of rank
$(n, \ell, \mathbb{F}_q^\sigma)$-equivalence classes of skew trinomial codes over $\mathbb{F}_q$
with fixed subfield $\mathbb{F}_{q_0}$:
$$N = \frac{(q - 1)^2}{\mathrm{lcm}\!\left(\frac{q_0 - 1}{\gcd(n, q_0 - 1)},
  \frac{q_0 - 1}{\gcd(m, q_0 - 1)}\right)}.$$ -/
def exampleFixedRankClassFormula (q q₀ n m : ℕ) : ℕ :=
  (q - 1) ^ 2 /
    Nat.lcm ((q₀ - 1) / Nat.gcd n (q₀ - 1))
      ((q₀ - 1) / Nat.gcd m (q₀ - 1))

theorem exampleFixedRankClassFormula_apply (q q₀ n m : ℕ) :
    exampleFixedRankClassFormula q q₀ n m =
      (q - 1) ^ 2 /
        Nat.lcm ((q₀ - 1) / Nat.gcd n (q₀ - 1))
          ((q₀ - 1) / Nat.gcd m (q₀ - 1)) := rfl

/-- Over `GaloisField p s` ($s \ne 0$) with $\sigma = \mathrm{Frob}_{\mathbb{F}_p}^r$ and fixed
subfield generator $\zeta$ of order $p^{\gcd(r, s)} - 1$, the rank-equivalence quotient
$(F^\times \times F^\times) \⧸ H_{\ell, F^\sigma}$ has cardinality
`exampleFixedRankClassFormula (p ^ s) (p ^ Nat.gcd r s) n (n - ℓ)`. -/
theorem card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField (p s r n ℓ : ℕ)
    [Fact p.Prime] (hs : s ≠ 0)
    {ζ : (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r))ˣ}
    (horder : orderOf (subfieldUnitsHom _ ζ) = p ^ Nat.gcd r s - 1) :
    let σ := (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r
    Nat.card (((GaloisField p s)ˣ × (GaloisField p s)ˣ) ⧸
        rankTrinomialSubgroup σ (fixedSubfield σ) n ℓ ζ) =
      exampleFixedRankClassFormula (p ^ s) (p ^ Nat.gcd r s) n (n - ℓ) := by
  intro σ
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hl_pos : 0 < Nat.gcd r s := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hs)
  let _ := Fintype.ofFinite (GaloisField p s)ˣ
  have hcard : Fintype.card (GaloisField p s)ˣ = p ^ s - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact galoisField_units_card p s hs
  exact card_quotient_rankTrinomialSubgroup_fixedSubfield σ hcard
    (Nat.one_lt_pow hl_pos.ne' hp1) horder

section Example5_4

/-- Over $q = 2^s$ with fixed subfield $\mathbb{F}_2$ ($q_0 = 2$), every pair in
$(\mathbb{F}_{2^s}^\times)^2$ forms a singleton rank-equivalence class and
`exampleFixedRankClassFormula (2 ^ s) 2 n m` equals $(2^s - 1)^2$. -/
theorem example5_4_fixed_F2 (s n m : ℕ) :
    exampleFixedRankClassFormula (2 ^ s) 2 n m = (2 ^ s - 1) ^ 2 := by
  dsimp [exampleFixedRankClassFormula]; simp

/-- Over $q = 2^s$ with fixed subfield $\mathbb{F}_{2^l}$, whenever $\gcd(n, 2^l - 1) = 1$ and
$\gcd(m, 2^l - 1) = 1$, `exampleFixedRankClassFormula (2 ^ s) (2 ^ l) n m` equals
$(2^s - 1)^2 / (2^l - 1)$. -/
theorem example5_4_coprime (s l n m : ℕ)
    (hn : Nat.gcd n (2 ^ l - 1) = 1) (hm : Nat.gcd m (2 ^ l - 1) = 1) :
    exampleFixedRankClassFormula (2 ^ s) (2 ^ l) n m = (2 ^ s - 1) ^ 2 / (2 ^ l - 1) := by
  dsimp [exampleFixedRankClassFormula]
  rw [hn, hm, Nat.div_one, Nat.lcm_self]

/-- Whenever $\gcd(n, 2^l - 1) = 1$, $(2^l - 1) / \gcd(m, 2^l - 1)$ divides $2^l - 1$, so
`exampleFixedRankClassFormula (2 ^ s) (2 ^ l) n m` equals $(2^s - 1)^2 / (2^l - 1)$ for every
$m \in \mathbb{N}$ even when $\gcd(m, 2^l - 1) \ne 1$. -/
theorem example5_4_case3a_count_unconditional (s l n m : ℕ) (hn : Nat.gcd n (2 ^ l - 1) = 1) :
    exampleFixedRankClassFormula (2 ^ s) (2 ^ l) n m = (2 ^ s - 1) ^ 2 / (2 ^ l - 1) := by
  dsimp [exampleFixedRankClassFormula]
  rw [hn, Nat.div_one,
    Nat.lcm_eq_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m (2 ^ l - 1)))]

/-- Over $q = 2^s$ with fixed subfield $\mathbb{F}_{2^l}$ ($l \ge 1$), when
$\gcd(n, 2^l - 1) = 2^l - 1$ ($2^l - 1 \mid n$) and $\gcd(m, 2^l - 1) = 1$,
`exampleFixedRankClassFormula (2 ^ s) (2 ^ l) n m` equals $(2^s - 1)^2 / (2^l - 1)$. -/
theorem example5_4_multiple (s l n m : ℕ) (hl : 0 < l)
    (hn : Nat.gcd n (2 ^ l - 1) = 2 ^ l - 1) (hm : Nat.gcd m (2 ^ l - 1) = 1) :
    exampleFixedRankClassFormula (2 ^ s) (2 ^ l) n m = (2 ^ s - 1) ^ 2 / (2 ^ l - 1) := by
  have hpos : 0 < 2 ^ l - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hl.ne' (by decide))
  dsimp [exampleFixedRankClassFormula]
  rw [hn, hm, Nat.div_self hpos, Nat.div_one, Nat.lcm_comm, Nat.lcm_one_right]

/-- Fixed-subfield rank-equivalence quotient counts on `GaloisField 2 s` ($s \ne 0$) with
$\sigma = \tau^r$:
1. For general $r$, $|(F^\times \times F^\times) \⧸ H_{\ell, F^\sigma}|$ equals
   `exampleFixedRankClassFormula (2 ^ s) (2 ^ Nat.gcd r s) n (n - ℓ)`.
2. When $\gcd(r, s) = 1$, $|(F^\times \times F^\times) \⧸ H_{\ell, F^\sigma}| = (2^s - 1)^2$. -/
theorem example5_4_galoisField_quotient_counts :
    (∀ (s r n ℓ : ℕ), s ≠ 0 →
        ∀ {ζ : (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 s)) ^ r))ˣ},
        orderOf (subfieldUnitsHom _ ζ) = 2 ^ Nat.gcd r s - 1 →
        Nat.card (((GaloisField 2 s)ˣ × (GaloisField 2 s)ˣ) ⧸
            rankTrinomialSubgroup
              ((FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 s)) ^ r)
              (fixedSubfield _) n ℓ ζ) =
          exampleFixedRankClassFormula (2 ^ s) (2 ^ Nat.gcd r s) n (n - ℓ)) ∧
      (∀ (s r n ℓ : ℕ), s ≠ 0 → Nat.gcd r s = 1 →
        ∀ {ζ : (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 s)) ^ r))ˣ},
        orderOf (subfieldUnitsHom _ ζ) = 2 ^ 1 - 1 →
        Nat.card (((GaloisField 2 s)ˣ × (GaloisField 2 s)ˣ) ⧸
            rankTrinomialSubgroup
              ((FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 s)) ^ r)
              (fixedSubfield _) n ℓ ζ) = (2 ^ s - 1) ^ 2) := by
  refine ⟨fun s r n ℓ hs ζ horder ↦
    card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField 2 s r n ℓ hs horder,
    fun s r n ℓ hs hgcd ζ horder ↦ ?_⟩
  have h := card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField 2 s r n ℓ hs
    (by simpa [hgcd] using horder)
  simpa [hgcd, example5_4_fixed_F2] using h

private lemma existsUnique_fin3_first_second {a b : ℕ} {Q : Fin a × Fin b × Fin 1 → Prop}
    (hex : ∃! t : Fin a × Fin b × Fin 1, Q t) :
    ∃! ij : Fin a × Fin b, Q (ij.1, ij.2, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim h₀ 0] at hbase
  refine ⟨(i₀, j₀), hbase, fun ⟨i, j⟩ hij ↦ ?_⟩
  have heq := huniq (i, j, 0) hij
  exact Prod.ext (congrArg (·.1) heq) (congrArg (·.2.1) heq)

/-- Unique coset representative families for rank $(n, \ell, \sigma, F^\sigma)$-equivalence over
$F = \mathrm{GaloisField}\ 2\ s$ ($s \ne 0$) with $\sigma = \tau^r$, $l = \gcd(r, s)$,
$n' = (2^s - 1) / (2^l - 1)$, $0 < \ell < n$, primitive $\xi \in F^\times$
($\mathrm{orderOf}(\xi) = 2^s - 1$), and any $a \in F^\times \times F^\times$:
1. When $\gcd(r, s) = 1$: unique $(\xi^i, \xi^j)$ with $i, j < 2^s - 1$;
2. When $\gcd(n, 2^l - 1) = 1$ and $\gcd(n - \ell, 2^l - 1) = 1$: unique
   $(\xi^{i + h n' [n]_r}, \xi^j)$ with $i < n'$, $j < n'$, and $h < 2^l - 1$;
3. When $2^l - 1 \mid n$ and $\gcd(n - \ell, 2^l - 1) = 1$: unique $(\xi^i, \xi^j)$ with
   $i < 2^s - 1$ and $j < n'$. -/
theorem example5_4_galoisField_reps {s r n ℓ : ℕ} (hs : s ≠ 0) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ξ : (GaloisField 2 s)ˣ} (horder : orderOf ξ = 2 ^ s - 1)
    (a : (GaloisField 2 s)ˣ × (GaloisField 2 s)ˣ) :
    let F := GaloisField 2 s
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ r
    let l := Nat.gcd r s
    let n' := (2 ^ s - 1) / (2 ^ l - 1)
    (l = 1 →
      ∃! ij : Fin (2 ^ s - 1) × Fin (2 ^ s - 1),
        IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a (ξ ^ (ij.1 : ℕ), ξ ^ (ij.2 : ℕ))) ∧
    (Nat.gcd n (2 ^ l - 1) = 1 → Nat.gcd (n - ℓ) (2 ^ l - 1) = 1 →
      ∃! ijh : Fin n' × Fin n' × Fin (2 ^ l - 1),
        IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a
          (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt 2 r n)), ξ ^ (ijh.2.1 : ℕ))) ∧
    (2 ^ l - 1 ∣ n → Nat.gcd (n - ℓ) (2 ^ l - 1) = 1 →
      ∃! ij : Fin (2 ^ s - 1) × Fin n',
        IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a (ξ ^ (ij.1 : ℕ), ξ ^ (ij.2 : ℕ))) := by
  intro F σ l n'
  have hl_pos : 0 < l := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hs)
  have hql_pos : 0 < 2 ^ l - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hl_pos.ne' (by decide))
  have hdvd_s : 2 ^ l - 1 ∣ 2 ^ s - 1 := by
    rcases Nat.gcd_dvd_right r s with ⟨k, hk⟩
    conv_rhs => rw [hk, pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ l) 1 k
  have hn'_mul : n' * (2 ^ l - 1) = 2 ^ s - 1 := Nat.div_mul_cancel hdvd_s
  have hrep := existsUnique_rankTrinomialEquiv_fixedSubfield_galoisField 2 s r hs h0 hℓ horder a
  change ∃! ijh : Fin (n' * Nat.gcd n (2 ^ l - 1)) × Fin (n' * Nat.gcd (n - ℓ) (2 ^ l - 1)) ×
      Fin (Nat.gcd ((2 ^ l - 1) / Nat.gcd n (2 ^ l - 1))
        ((2 ^ l - 1) / Nat.gcd (n - ℓ) (2 ^ l - 1))),
    IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a
      (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt 2 r n)), ξ ^ (ijh.2.1 : ℕ)) at hrep
  refine ⟨fun hl1 ↦ ?_, fun hn1 hm1 ↦ ?_, fun hndvd hm1 ↦ ?_⟩
  · have h2l : 2 ^ l - 1 = 1 := by rw [hl1]; decide
    have hd0 : Nat.gcd n (2 ^ l - 1) = 1 := by rw [h2l, Nat.gcd_one_right]
    have hdℓ : Nat.gcd (n - ℓ) (2 ^ l - 1) = 1 := by rw [h2l, Nat.gcd_one_right]
    have hn'_eq : n' * Nat.gcd n (2 ^ l - 1) = 2 ^ s - 1 := by
      rw [hd0, mul_one, ← hn'_mul, h2l, mul_one]
    have hm'_eq : n' * Nat.gcd (n - ℓ) (2 ^ l - 1) = 2 ^ s - 1 := by
      rw [hdℓ, mul_one, ← hn'_mul, h2l, mul_one]
    have hd' : Nat.gcd ((2 ^ l - 1) / Nat.gcd n (2 ^ l - 1))
        ((2 ^ l - 1) / Nat.gcd (n - ℓ) (2 ^ l - 1)) = 1 := by rw [hd0, hdℓ, h2l]; decide
    rw [hn'_eq, hm'_eq, hd'] at hrep
    simpa using existsUnique_fin3_first_second hrep
  · have hd' : Nat.gcd ((2 ^ l - 1) / Nat.gcd n (2 ^ l - 1))
        ((2 ^ l - 1) / Nat.gcd (n - ℓ) (2 ^ l - 1)) = 2 ^ l - 1 := by
      rw [hn1, hm1, Nat.div_one, Nat.gcd_self]
    have hA : n' * Nat.gcd n (2 ^ l - 1) = n' := by rw [hn1, mul_one]
    have hB : n' * Nat.gcd (n - ℓ) (2 ^ l - 1) = n' := by rw [hm1, mul_one]
    rw [hA, hB, hd'] at hrep
    exact hrep
  · have hd0 : Nat.gcd n (2 ^ l - 1) = 2 ^ l - 1 := Nat.gcd_eq_right hndvd
    have hA : n' * Nat.gcd n (2 ^ l - 1) = 2 ^ s - 1 := by rw [hd0, hn'_mul]
    have hB : n' * Nat.gcd (n - ℓ) (2 ^ l - 1) = n' := by rw [hm1, mul_one]
    have hd' : Nat.gcd ((2 ^ l - 1) / Nat.gcd n (2 ^ l - 1))
        ((2 ^ l - 1) / Nat.gcd (n - ℓ) (2 ^ l - 1)) = 1 := by
      rw [hd0, hm1, Nat.div_self hql_pos, Nat.div_one, Nat.gcd_one_left]
    rw [hA, hB, hd'] at hrep
    simpa using existsUnique_fin3_first_second hrep

private lemma not_isRankTrinomialEquiv_one_xi_galoisField_2_4
    {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n) {ξ : (GaloisField 2 4)ˣ} (horder : orderOf ξ = 15)
    (b₀ : (GaloisField 2 4)ˣ) :
    let F := GaloisField 2 4
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 2
    ¬ IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ (1, ξ) (b₀, 1) := by
  intro F σ heq
  obtain ⟨α, _, haℓ⟩ := heq.exists_norm
  have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
    (α : fixedSubfield σ).2
  let _ := Fintype.ofFinite (fixedSubfield σ)ˣ
  have hcard3 : Fintype.card (fixedSubfield σ)ˣ = 3 := by
    rw [← Nat.card_eq_fintype_card]
    simpa using natCard_units_fixedSubfield_frobeniusAlgHom_pow 2 4 2 (by decide)
  have hα3 : (((α : fixedSubfield σ) : F)) ^ 3 = 1 := by
    have hp := pow_card_eq_one (x := α); rw [hcard3] at hp
    simpa [Units.val_pow_eq_pow_val] using
      congrArg (fun u : (fixedSubfield σ)ˣ ↦ ((u : fixedSubfield σ) : F)) hp
  rw [Function.iterate_fixed hfix, normPower_of_fixed σ hfix, Units.val_one] at haℓ
  have hξ3 : ξ ^ 3 = 1 := by
    apply Units.ext
    have hcube : (ξ : F) ^ 3 * ((((α : fixedSubfield σ) : F) ^ 3) ^ (n - ℓ)) = 1 := by
      calc (ξ : F) ^ 3 * ((((α : fixedSubfield σ) : F) ^ 3) ^ (n - ℓ)) =
            ((ξ : F) * ((α : fixedSubfield σ) : F) ^ (n - ℓ)) ^ 3 := by ring
        _ = 1 ^ 3 := by rw [haℓ]
        _ = 1 := one_pow 3
    rw [hα3, one_pow, mul_one] at hcube
    simpa [Units.val_pow_eq_pow_val] using hcube
  have hdvd : 15 ∣ 3 := horder ▸ orderOf_dvd_of_pow_eq_one hξ3
  omega

/-- On $F = \mathrm{GaloisField}\ 2\ 4$ ($s = 4, r = 2, l = 2, n' = 5$) with $\sigma = \tau^2$ and
fixed subfield $F^\sigma$ of size $4$:
1. At even parameters $n = 12, \ell = 6$, $\gcd(12, 3) = \gcd(12 - 6, 3) = 3 \ne 1$ and the rank
   trinomial quotient has cardinality $225 \ne 75 = (2^4 - 1)^2 / (2^2 - 1)$.
2. At even parameters $n = 4, \ell = 2$ (where $\gcd(4, 3) = \gcd(2, 3) = 1$), $(1, \xi)$ is not
   rank-equivalent to $(\xi^{5 h}, 1)$ for any $h \in \mathbb{N}$. -/
theorem example5_4_case2_counterexample {ξ : (GaloisField 2 4)ˣ} (horder : orderOf ξ = 15) :
    let F := GaloisField 2 4
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 2
    ∃ ζ : (fixedSubfield σ)ˣ,
      Subgroup.zpowers ζ = ⊤ ∧ orderOf (subfieldUnitsHom _ ζ) = 3 ∧
        Nat.gcd 12 3 = 3 ∧ Nat.gcd (12 - 6) 3 = 3 ∧
        Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 12 6 ζ) = 225 ∧
        225 ≠ (2 ^ 4 - 1) ^ 2 / (2 ^ 2 - 1) ∧
        ∀ h : ℕ, ¬ IsRankTrinomialEquiv σ (fixedSubfield σ)
          (by decide : 0 < 2) (by decide : 2 < 4) (1, ξ) (ξ ^ (h * 5), 1) := by
  intro F σ
  obtain ⟨ζ, hζ_gen, hζ_ord, _⟩ :=
    exists_fixedSubfield_primitive_of_galoisField 2 4 2 (by decide) horder
  have hq := card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField 2 4 2 12 6
    (by decide) hζ_ord
  have hq' : Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 12 6 ζ) = 225 := by
    change Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 12 6 ζ) =
      exampleFixedRankClassFormula (2 ^ 4) (2 ^ Nat.gcd 2 4) 12 (12 - 6) at hq
    rw [hq]; decide
  exact ⟨ζ, hζ_gen, by simpa using hζ_ord, by decide, by decide, hq', by decide,
    fun h ↦ not_isRankTrinomialEquiv_one_xi_galoisField_2_4 _ _ horder (ξ ^ (h * 5))⟩

/-- On $F = \mathrm{GaloisField}\ 2\ 4$ ($s = 4, r = 2, l = 2, n' = 5$) with $\sigma = \tau^2$:
1. At odd parameters $n = 7, \ell = 1$ with $\gcd(7, 3) = 1$, $\gcd(7 - 1, 3) = 3 \ne 1$,
   $d = \gcd(3 / \gcd(7, 3), 3 / \gcd(7 - 1, 3)) = 1 \ne 3$, and $(1, \xi)$ is not rank-equivalent
   to $(\xi^{5 h}, 1)$ for any $h \in \mathbb{N}$.
2. At odd parameters $n = 5, \ell = 3$ where both $\gcd(5, 3) = 1$ and $\gcd(5 - 3, 3) = 1$ hold,
   $(1, \xi)$ is still not rank-equivalent to $(\xi^{5 h}, 1)$ for any $h \in \mathbb{N}$. -/
theorem example5_4_case3a_counterexample {ξ : (GaloisField 2 4)ˣ} (horder : orderOf ξ = 15) :
    let F := GaloisField 2 4
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 2
    7 % 2 = 1 ∧ 1 % 2 = 1 ∧ Nat.gcd 7 3 = 1 ∧
      Nat.gcd (7 - 1) 3 = 3 ∧ Nat.gcd (7 - 1) 3 ≠ 1 ∧
      Nat.gcd (3 / Nat.gcd 7 3) (3 / Nat.gcd (7 - 1) 3) = 1 ∧ (1 : ℕ) ≠ 2 ^ 2 - 1 ∧
      (∀ h : ℕ, ¬ IsRankTrinomialEquiv σ (fixedSubfield σ)
        (by decide : 0 < 1) (by decide : 1 < 7) (1, ξ) (ξ ^ (h * 5), 1)) ∧
      5 % 2 = 1 ∧ 3 % 2 = 1 ∧ Nat.gcd 5 3 = 1 ∧ Nat.gcd (5 - 3) 3 = 1 ∧
      (∀ h : ℕ, ¬ IsRankTrinomialEquiv σ (fixedSubfield σ)
        (by decide : 0 < 3) (by decide : 3 < 5) (1, ξ) (ξ ^ (h * 5), 1)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun h ↦ not_isRankTrinomialEquiv_one_xi_galoisField_2_4 _ _ horder (ξ ^ (h * 5)),
    by decide, by decide, by decide, by decide,
    fun h ↦ not_isRankTrinomialEquiv_one_xi_galoisField_2_4 _ _ horder (ξ ^ (h * 5))⟩

/-- On $F = \mathrm{GaloisField}\ 2\ 4$ ($s = 4, r = 2, l = 2, 2^l - 1 = 3$) with $\sigma = \tau^2$,
at odd parameters $n = 9, \ell = 3$ satisfying $3 \mid 9$, $\gcd(9 - 3, 3) = 3 \ne 1$ and the rank
trinomial quotient has cardinality $225 \ne 75 = (2^4 - 1)^2 / (2^2 - 1)$. -/
theorem example5_4_case3b_d_ell_counterexample {ξ : (GaloisField 2 4)ˣ} (horder : orderOf ξ = 15) :
    let F := GaloisField 2 4
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 2
    ∃ ζ : (fixedSubfield σ)ˣ,
      Subgroup.zpowers ζ = ⊤ ∧ orderOf (subfieldUnitsHom _ ζ) = 3 ∧
        9 % 2 = 1 ∧ 3 % 2 = 1 ∧ (2 ^ 2 - 1) ∣ 9 ∧
        Nat.gcd (9 - 3) 3 = 3 ∧ Nat.gcd (9 - 3) 3 ≠ 1 ∧
        Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 9 3 ζ) = 225 ∧
        225 ≠ (2 ^ 4 - 1) ^ 2 / (2 ^ 2 - 1) := by
  intro F σ
  obtain ⟨ζ, hζ_gen, hζ_ord, _⟩ :=
    exists_fixedSubfield_primitive_of_galoisField 2 4 2 (by decide) horder
  have hq := card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField 2 4 2 9 3
    (by decide) hζ_ord
  have hq' : Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 9 3 ζ) = 225 := by
    change Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 9 3 ζ) =
      exampleFixedRankClassFormula (2 ^ 4) (2 ^ Nat.gcd 2 4) 9 (9 - 3) at hq
    rw [hq]; decide
  exact ⟨ζ, hζ_gen, by simpa using hζ_ord, by decide, by decide, by decide, by decide, by decide,
    hq', by decide⟩

/-- On $F = \mathrm{GaloisField}\ 2\ 8$ ($s = 8, r = 4, l = 4, 2^l - 1 = 15, n' = 17$) with
$\sigma = \tau^4$ and odd parameters $n = 3, \ell = 1$ ($3 \mid 2^4 - 1$), $\gcd(3, 15) = 3 \ne 15$,
$d = \gcd(15 / 3, 15 / 1) = 5 \ne 1$, and the rank trinomial quotient has cardinality
$4335 > 3 \cdot 17^2 = 867$. -/
theorem example5_4_case3b_counterexample {ξ : (GaloisField 2 8)ˣ} (horder : orderOf ξ = 255) :
    let F := GaloisField 2 8
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 4
    ∃ ζ : (fixedSubfield σ)ˣ,
      Subgroup.zpowers ζ = ⊤ ∧ orderOf (subfieldUnitsHom _ ζ) = 15 ∧
        3 ∣ 2 ^ 4 - 1 ∧
        Nat.gcd 3 15 = 3 ∧ Nat.gcd 3 15 ≠ 15 ∧
        Nat.gcd (15 / Nat.gcd 3 15) (15 / Nat.gcd (3 - 1) 15) = 5 ∧
        Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 3 1 ζ) = 4335 ∧
        3 * 17 ^ 2 < 4335 := by
  intro F σ
  obtain ⟨ζ, hζ_gen, hζ_ord, _⟩ :=
    exists_fixedSubfield_primitive_of_galoisField 2 8 4 (by decide) horder
  have hq := card_quotient_rankTrinomialSubgroup_fixedSubfield_galoisField 2 8 4 3 1
    (by decide) hζ_ord
  have hq' : Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 3 1 ζ) = 4335 := by
    change Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) 3 1 ζ) =
      exampleFixedRankClassFormula (2 ^ 8) (2 ^ Nat.gcd 4 8) 3 (3 - 1) at hq
    rw [hq]; decide
  exact ⟨ζ, hζ_gen, by simpa using hζ_ord, by decide, by decide, by decide, by decide, hq',
    by decide⟩

end Example5_4

end Papers.arxiv_2507_17571
