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
# Hamming Equivalence Examples over $\mathbb{F}_8$ and $\mathbb{F}_9$

This module formalizes the Hamming-metric skew trinomial code classifications, unique coset
representatives, and counterexamples over $\mathbb{F}_8$ and $\mathbb{F}_9$ from Section 5.1 (and
the concrete $\mathbb{F}_9 / \mathbb{F}_3$ central-trinomial witness for Remark 4.6) of Hassan
Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over
Finite Fields* (`arXiv:2507.17571v2`), instantiated directly on `GaloisField 2 3`,
`GaloisField 3 2`, `FiniteField.frobeniusAlgHom`, `fixedSubfield`, and `hammingTrinomialSubgroup`.

## Main declarations

- `example5_2_len6_counts`, `example5_2_gcd_qInt_one_seven`, `example5_2_gcd_qInt_two_seven`,
  `example5_2_class_counts`, `example5_2_galoisField_quotient_card`, `example5_2_galoisField_reps`,
  `example5_2_case2a_counterexample`, `example5_2_case2c_vacuous`: Hamming equivalence over
  $\mathbb{F}_8$ for $\sigma = \tau$ and $\sigma = \tau^2$.
- `example5_3_qInt_eq`, `example5_3_len5_counts`, `example5_3_gcd_qInt_eight`,
  `example5_3_subcases`, `example5_3_galoisField_quotient_card`, `example5_3_galoisField_reps`,
  `remark_4_6_galoisField_3_2_equiv`, `example5_3_errata_counterexamples`: Hamming equivalence over
  $\mathbb{F}_9$.

## Source correspondence

- Section 5.1, Example 5.2 (`Version_2.tex:2133-2189`): `example5_2_gcd_qInt_one_seven`,
  `example5_2_gcd_qInt_two_seven`, `example5_2_class_counts`,
  `example5_2_galoisField_quotient_card`, `example5_2_galoisField_reps`,
  `example5_2_case2a_counterexample`, `example5_2_case2c_vacuous`, plus finite-length
  specialization corollary `example5_2_len6_counts` ($n = 6$).
- Section 5.1, Example 5.3 (`Version_2.tex:2193-2230`) & Remark 4.6 (`Version_2.tex:1549-1556`):
  `example5_3_qInt_eq`, `example5_3_gcd_qInt_eight`, `example5_3_subcases`,
  `example5_3_galoisField_quotient_card`, `example5_3_galoisField_reps`,
  `remark_4_6_galoisField_3_2_equiv`, `example5_3_errata_counterexamples`, plus finite-length
  specialization corollary `example5_3_len5_counts` ($n = 5$).

## Formalization Notes

- Remark 4.6 (`Version_2.tex:1554`): on `GaloisField 3 2` at central trinomial parameters
  $n = 4, \ell = 2$, $(1, 1)$ and $(1, -1)$ lie in $\mathbb{F}_3^\times \times \mathbb{F}_3^\times$
  yet are Hamming $(4, 2, \sigma)$-equivalent (`remark_4_6_galoisField_3_2_equiv`).
- Example 5.2 Case 2 (`Version_2.tex:2174-2188`): Case 2 conditions are stated in terms of
  $\gcd(n, \ell)$ rather than $\gcd(n - \ell, 3)$; Case 2(a) fails at $n = 4, \ell = 1$
  (`example5_2_case2a_counterexample`), Case 2(c) is vacuous (`example5_2_case2c_vacuous`), and the
  repaired conditions on $n \bmod 3$ and $(n - \ell) \bmod 3$ are proved in
  `example5_2_galoisField_reps`.
- Example 5.3(1)–(2) (`Version_2.tex:2211-2225`): when $n$ and $\ell$ are both odd, $n - \ell$ is
  even so $\gcd([n - \ell]_1, 8) \in \{4, 8\}$ rather than $1$, and when $n \equiv n - \ell \equiv
  2 \pmod 4$, $d = 2$ and the class count is $32$ rather than $16$
  (`example5_3_errata_counterexamples`); the repaired subcases are proved in
  `example5_3_galoisField_reps`.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

private lemma existsUnique_fin3_third {c : ℕ} {Q : Fin 1 × Fin 1 × Fin c → Prop}
    (hex : ∃! t : Fin 1 × Fin 1 × Fin c, Q t) :
    ∃! h : Fin c, Q (0, 0, h) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim i₀ 0, Subsingleton.elim j₀ 0] at hbase
  exact ⟨h₀, hbase, fun h hh ↦ congrArg (·.2.2) (huniq (0, 0, h) hh)⟩

private lemma existsUnique_fin3_second {b : ℕ} {Q : Fin 1 × Fin b × Fin 1 → Prop}
    (hex : ∃! t : Fin 1 × Fin b × Fin 1, Q t) :
    ∃! j : Fin b, Q (0, j, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim i₀ 0, Subsingleton.elim h₀ 0] at hbase
  exact ⟨j₀, hbase, fun j hj ↦ congrArg (·.2.1) (huniq (0, j, 0) hj)⟩

private lemma existsUnique_fin3_first {a : ℕ} {Q : Fin a × Fin 1 × Fin 1 → Prop}
    (hex : ∃! t : Fin a × Fin 1 × Fin 1, Q t) :
    ∃! i : Fin a, Q (i, 0, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim j₀ 0, Subsingleton.elim h₀ 0] at hbase
  exact ⟨i₀, hbase, fun i hi ↦ congrArg (·.1) (huniq (i, 0, 0) hi)⟩

private lemma existsUnique_fin3_first_second {a b : ℕ} {Q : Fin a × Fin b × Fin 1 → Prop}
    (hex : ∃! t : Fin a × Fin b × Fin 1, Q t) :
    ∃! ij : Fin a × Fin b, Q (ij.1, ij.2, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim h₀ 0] at hbase
  refine ⟨(i₀, j₀), hbase, fun ⟨i, j⟩ hij ↦ ?_⟩
  have heq := huniq (i, j, 0) hij
  exact Prod.ext (congrArg (·.1) heq) (congrArg (·.2.1) heq)

private lemma existsUnique_fin3_second_third {b c : ℕ} {Q : Fin 1 × Fin b × Fin c → Prop}
    (hex : ∃! t : Fin 1 × Fin b × Fin c, Q t) :
    ∃! jh : Fin b × Fin c, Q (0, jh.1, jh.2) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim i₀ 0] at hbase
  refine ⟨(j₀, h₀), hbase, fun ⟨j, h⟩ hjh ↦ ?_⟩
  have heq := huniq (0, j, h) hjh
  exact Prod.ext (congrArg (·.2.1) heq) (congrArg (·.2.2) heq)

private lemma existsUnique_pow_of_coprime {G : Type*} [Group G] {ξ : G} {M q : ℕ}
    (hM : 0 < M) (hord : orderOf ξ = M) (hcop : Nat.Coprime q M) {P : G → Prop}
    (hex : ∃! h : Fin M, P (ξ ^ ((h : ℕ) * q))) :
    ∃! i : Fin M, P (ξ ^ (i : ℕ)) := by
  let f : Fin M → Fin M := fun h ↦ ⟨((h : ℕ) * q) % M, Nat.mod_lt _ hM⟩
  have hpowM : ξ ^ M = 1 := hord ▸ pow_orderOf_eq_one ξ
  have hf_pow : ∀ h : Fin M, ξ ^ ((h : ℕ) * q) = ξ ^ (f h : ℕ) := fun h ↦ by
    conv_lhs => rw [← Nat.div_add_mod ((h : ℕ) * q) M, pow_add, pow_mul, hpowM, one_pow, one_mul]
  have hf_inj : Function.Injective f := fun h₁ h₂ heq ↦ by
    have hmod : Nat.ModEq M ((h₁ : ℕ) * q) ((h₂ : ℕ) * q) := congrArg Fin.val heq
    have hmod' : Nat.ModEq M (h₁ : ℕ) (h₂ : ℕ) := hmod.cancel_right_of_coprime hcop.symm
    change (h₁ : ℕ) % M = (h₂ : ℕ) % M at hmod'
    rw [Nat.mod_eq_of_lt h₁.isLt, Nat.mod_eq_of_lt h₂.isLt] at hmod'
    exact Fin.ext hmod'
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  simp_rw [hf_pow] at hex
  obtain ⟨h₀, hh₀, huniq⟩ := hex
  refine ⟨f h₀, hh₀, fun i hi ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hf_bij.2 i
  exact congrArg f (huniq h hi)

/-! ### Skew $(\ell, \sigma)$-trinomial codes over $\mathbb{F}_8$ -/

section Example5_2

/-- Concrete specialization corollary at length $n = 6$ over $\mathbb{F}_8$ ($q = 8, p = 2, r = 1$):
$[6]_1 = 63$, $[3]_1 = 7$, $[2]_1 = 3$, $[1]_1 = 1$, $d_6 = d_3 = 7$, $N_{(6, 3, \sigma)} = 49$,
and $N_{(6, \ell, \sigma)} = 7$ for $\ell \in \{1, 2\}$. -/
theorem example5_2_len6_counts :
    qInt 2 1 6 = 63 ∧
      qInt 2 1 3 = 7 ∧
      qInt 2 1 2 = 3 ∧
      qInt 2 1 1 = 1 ∧
      Nat.gcd (qInt 2 1 6) 7 = 7 ∧
      Nat.gcd (qInt 2 1 3) 7 = 7 ∧
      exampleHammingClassFormula 8 2 1 6 3 = 49 ∧
      exampleHammingClassFormula 8 2 1 6 1 = 7 ∧
      exampleHammingClassFormula 8 2 1 6 (6 - 1) = 7 ∧
      exampleHammingClassFormula 8 2 1 6 2 = 7 ∧
      exampleHammingClassFormula 8 2 1 6 (6 - 2) = 7 := by
  decide

private theorem qInt_two_one_mod_seven (k : ℕ) :
    qInt 2 1 k % 7 = if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qInt_succ' 2 1 k]
    have hmod : (2 ^ 1 * qInt 2 1 k + 1) % 7 = (2 * (qInt 2 1 k % 7) + 1) % 7 := by omega
    rw [hmod, ih]
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with hk0 | hk1 | hk2
    · have hk1' : (k + 1) % 3 = 1 := by omega
      simp [hk0, hk1']
    · have hk2' : (k + 1) % 3 = 2 := by omega
      simp [hk1, hk2']
    · have hk0' : (k + 1) % 3 = 0 := by omega
      simp [hk2, hk0']

private theorem qInt_two_two_mod_seven (k : ℕ) :
    qInt 2 2 k % 7 = if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qInt_succ' 2 2 k]
    have hmod : (2 ^ 2 * qInt 2 2 k + 1) % 7 = (4 * (qInt 2 2 k % 7) + 1) % 7 := by omega
    rw [hmod, ih]
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with hk0 | hk1 | hk2
    · have hk1' : (k + 1) % 3 = 1 := by omega
      simp [hk0, hk1']
    · have hk2' : (k + 1) % 3 = 2 := by omega
      simp [hk1, hk2']
    · have hk0' : (k + 1) % 3 = 0 := by omega
      simp [hk2, hk0']

/-- For every $n \in \mathbb{N}$, $\gcd([n]_1, 7) = 7$ if $3 \mid n$ and $1$ otherwise. -/
theorem example5_2_gcd_qInt_one_seven (n : ℕ) :
    Nat.gcd (qInt 2 1 n) 7 = if n % 3 = 0 then 7 else 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 7 (qInt 2 1 n), qInt_two_one_mod_seven]
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with h0 | h1 | h2 <;> simp [*]

/-- For every $n \in \mathbb{N}$, $\gcd([n]_2, 7) = 7$ if $3 \mid n$ and $1$ otherwise. -/
theorem example5_2_gcd_qInt_two_seven (n : ℕ) :
    Nat.gcd (qInt 2 2 n) 7 = if n % 3 = 0 then 7 else 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 7 (qInt 2 2 n), qInt_two_two_mod_seven]
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with h0 | h1 | h2 <;> simp [*]

/-- For $r \in \{1, 2\}$ and $n, m \in \mathbb{N}$, `exampleHammingClassFormula 8 2 r n m` equals
$49$ when $3 \mid n$ and $3 \mid m$, and $7$ otherwise. -/
theorem example5_2_class_counts {r : ℕ} (hr : r = 1 ∨ r = 2) (n m : ℕ) :
    exampleHammingClassFormula 8 2 r n m =
      if n % 3 = 0 ∧ m % 3 = 0 then 49 else 7 := by
  have hgcd : ∀ k : ℕ, Nat.gcd (qInt 2 r k) 7 = if k % 3 = 0 then 7 else 1 := by
    rcases hr with rfl | rfl
    · exact example5_2_gcd_qInt_one_seven
    · exact example5_2_gcd_qInt_two_seven
  rw [exampleHammingClassFormula_apply, hgcd n, hgcd m]
  by_cases hn : n % 3 = 0 <;> by_cases hm : m % 3 = 0 <;> simp [hn, hm]

/-- Over $F = \mathrm{GaloisField}\ 2\ 3$ with $\sigma = \tau^r$ ($r \in \{1, 2\}$) and primitive
$\xi \in F^\times$, the quotient $(F^\times \times F^\times) \⧸ H_{\ell,\sigma}$ has cardinality
$49$ if $3 \mid n$ and $3 \mid n - \ell$, and $7$ otherwise. -/
theorem example5_2_galoisField_quotient_card {r n ℓ : ℕ} (hr : r = 1 ∨ r = 2)
    {ξ : (GaloisField 2 3)ˣ} (horder : orderOf ξ = 7) :
    let F := GaloisField 2 3
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ r
    Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ n ℓ ξ) =
      if n % 3 = 0 ∧ (n - ℓ) % 3 = 0 then 49 else 7 := by
  have h := card_quotient_hammingTrinomialSubgroup_galoisField 2 3 r n ℓ three_ne_zero horder
  change Nat.card (((GaloisField 2 3)ˣ × (GaloisField 2 3)ˣ) ⧸
      hammingTrinomialSubgroup _ n ℓ ξ) =
    exampleHammingClassFormula 8 2 r n (n - ℓ) at h
  rwa [example5_2_class_counts hr n (n - ℓ)] at h

/-- Complete unique-representative classification on $F = \mathrm{GaloisField}\ 2\ 3$ for
$\sigma = \tau^r$ ($r \in \{1, 2\}$), $0 < \ell < n$, primitive $\xi \in F^\times$
($\mathrm{orderOf}(\xi) = 7$), and any $a \in F^\times \times F^\times$ across the four residue
cases of $(n \bmod 3, (n - \ell) \bmod 3)$:
1. $3 \nmid n$ and $3 \nmid n - \ell$: unique $(\xi^{h [n]_r}, 1)$ ($h < 7$), and equivalently
   unique $(\xi^i, 1)$ ($i < 7$);
2. $3 \mid n$ and $3 \mid n - \ell$: unique $(\xi^i, \xi^j)$ ($i, j < 7$);
3. $3 \nmid n$ and $3 \mid n - \ell$: unique $(1, \xi^j)$ ($j < 7$);
4. $3 \mid n$ and $3 \nmid n - \ell$: unique $(\xi^i, 1)$ ($i < 7$). -/
theorem example5_2_galoisField_reps {r n ℓ : ℕ} (hr : r = 1 ∨ r = 2)
    (h0 : 0 < ℓ) (hℓ : ℓ < n) {ξ : (GaloisField 2 3)ˣ} (horder : orderOf ξ = 7)
    (a : (GaloisField 2 3)ˣ × (GaloisField 2 3)ˣ) :
    let F := GaloisField 2 3
    let _ := Classical.decEq F
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ r
    (n % 3 ≠ 0 → (n - ℓ) % 3 ≠ 0 →
      (∃! h : Fin 7, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ ((h : ℕ) * qInt 2 r n), 1)) ∧
      (∃! i : Fin 7, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ (i : ℕ), 1))) ∧
    (n % 3 = 0 → (n - ℓ) % 3 = 0 →
      ∃! ij : Fin 7 × Fin 7, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ (ij.1 : ℕ), ξ ^ (ij.2 : ℕ))) ∧
    (n % 3 ≠ 0 → (n - ℓ) % 3 = 0 →
      ∃! j : Fin 7, IsHammingTrinomialEquiv σ h0 hℓ a (1, ξ ^ (j : ℕ))) ∧
    (n % 3 = 0 → (n - ℓ) % 3 ≠ 0 →
      ∃! i : Fin 7, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ (i : ℕ), 1)) := by
  intro F _ σ
  have hgcd : ∀ k : ℕ, Nat.gcd (qInt 2 r k) 7 = if k % 3 = 0 then 7 else 1 := by
    rcases hr with rfl | rfl
    · exact example5_2_gcd_qInt_one_seven
    · exact example5_2_gcd_qInt_two_seven
  have hrep := existsUnique_hammingTrinomialEquiv_galoisField 2 3 r three_ne_zero h0 hℓ horder a
  change ∃! ijh : Fin (Nat.gcd (qInt 2 r n) 7) × Fin (Nat.gcd (qInt 2 r (n - ℓ)) 7) ×
      Fin (Nat.gcd (7 / Nat.gcd (qInt 2 r n) 7) (7 / Nat.gcd (qInt 2 r (n - ℓ)) 7)),
    IsHammingTrinomialEquiv σ h0 hℓ a
      (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt 2 r n), ξ ^ (ijh.2.1 : ℕ)) at hrep
  refine ⟨fun hn hm ↦ ?_, fun hn hm ↦ ?_, fun hn hm ↦ ?_, fun hn hm ↦ ?_⟩
  · have hd0 : Nat.gcd (qInt 2 r n) 7 = 1 := by simp [hgcd, hn]
    have hdℓ : Nat.gcd (qInt 2 r (n - ℓ)) 7 = 1 := by simp [hgcd, hm]
    rw [hd0, hdℓ, show Nat.gcd (7 / 1) (7 / 1) = 7 by decide] at hrep
    have hh : ∃! h : Fin 7, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ ((h : ℕ) * qInt 2 r n), 1) := by
      simpa using existsUnique_fin3_third hrep
    exact ⟨hh, existsUnique_pow_of_coprime (P := fun x ↦ IsHammingTrinomialEquiv σ h0 hℓ a (x, 1))
      (by decide) horder hd0 hh⟩
  · have hd0 : Nat.gcd (qInt 2 r n) 7 = 7 := by simp [hgcd, hn]
    have hdℓ : Nat.gcd (qInt 2 r (n - ℓ)) 7 = 7 := by simp [hgcd, hm]
    rw [hd0, hdℓ, show Nat.gcd (7 / 7) (7 / 7) = 1 by decide] at hrep
    simpa using existsUnique_fin3_first_second hrep
  · have hd0 : Nat.gcd (qInt 2 r n) 7 = 1 := by simp [hgcd, hn]
    have hdℓ : Nat.gcd (qInt 2 r (n - ℓ)) 7 = 7 := by simp [hgcd, hm]
    rw [hd0, hdℓ, show Nat.gcd (7 / 1) (7 / 7) = 1 by decide] at hrep
    simpa using existsUnique_fin3_second hrep
  · have hd0 : Nat.gcd (qInt 2 r n) 7 = 7 := by simp [hgcd, hn]
    have hdℓ : Nat.gcd (qInt 2 r (n - ℓ)) 7 = 1 := by simp [hgcd, hm]
    rw [hd0, hdℓ, show Nat.gcd (7 / 7) (7 / 1) = 1 by decide] at hrep
    simpa using existsUnique_fin3_first hrep

/-- On $F = \mathrm{GaloisField}\ 2\ 3$ with $\sigma = \tau^2$ ($r = 2$), $n = 4$, $\ell = 1$, and
primitive $\xi \in F^\times$, $\gcd(4, 3) = \gcd(4, 1) = 1$, yet $\gcd([4 - 1]_2, 7) = 7 \ne 1$ and
$(1, \xi)$ is not Hamming $(4, 1, \sigma)$-equivalent to $(\xi^{i [4]_2}, 1)$ for any
$i \in \mathbb{N}$. -/
theorem example5_2_case2a_counterexample
    {ξ : (GaloisField 2 3)ˣ} (horder : orderOf ξ = 7) :
    let F := GaloisField 2 3
    let _ := Classical.decEq F
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 2
    Nat.gcd 4 3 = 1 ∧ Nat.gcd 4 1 = 1 ∧
      Nat.gcd (qInt 2 2 (4 - 1)) 7 = 7 ∧ Nat.gcd (qInt 2 2 (4 - 1)) 7 ≠ 1 ∧
      ∀ i : ℕ, ¬ IsHammingTrinomialEquiv σ (by decide : 0 < 1) (by decide : 1 < 4)
        (1, ξ) (ξ ^ (i * qInt 2 2 4), 1) := by
  intro F _ σ
  let _ := Fintype.ofFinite Fˣ
  refine ⟨by decide, by decide, by decide, by decide, fun i heq ↦ ?_⟩
  obtain ⟨α, _, haℓ⟩ := (isHammingTrinomialEquiv_iff_exists_norm σ _ _ _ _).mp heq
  dsimp only at haℓ
  have hσ : ∀ a : F, σ a = a ^ (2 ^ 2) := frobeniusAlgHom_pow_galoisField_apply 2 3 2
  have hpow7 : α ^ 7 = 1 := by
    have h := pow_card_eq_one (x := α)
    rwa [← Nat.card_eq_fintype_card, galoisField_units_card 2 3 three_ne_zero] at h
  have hnorm : normPower σ 0 ((σ : F → F)^[1] (α : F)) (4 - 1) = 1 := by
    rw [iterate_frobeniusPow σ hσ, normPower_frobeniusPow_eq_pow_qInt σ hσ, ← pow_mul]
    rw [show 2 ^ (2 * 1) * qInt 2 2 (4 - 1) = 7 * 12 by decide, pow_mul]
    have h7 : (α : F) ^ 7 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow7
    rw [h7, one_pow]
  rw [hnorm, mul_one, Units.val_one] at haℓ
  have hξ1 : ξ = 1 := Units.ext haℓ
  rw [hξ1, orderOf_one] at horder; omega

/-- If $\gcd(n, 3) = 1$, then $\gcd(n, \ell) \ne 3$ for every $\ell \in \mathbb{N}$. -/
theorem example5_2_case2c_vacuous (n ℓ : ℕ) (hn : Nat.gcd n 3 = 1) :
    Nat.gcd n ℓ ≠ 3 := by
  intro h3
  have hdiv : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd (h3 ▸ Nat.gcd_dvd_left n ℓ) dvd_rfl
  omega

end Example5_2

/-! ### Skew $(\ell, \sigma)$-trinomial codes over $\mathbb{F}_9$ -/

section Example5_3

/-- For $p = 3$ and $r = 1$, $[i]_1 = (3^i - 1) / 2$. -/
theorem example5_3_qInt_eq (i : ℕ) : qInt 3 1 i = (3 ^ i - 1) / 2 := by
  have h := mul_qInt_eq_pow_sub_one 3 1 i
  change 2 * qInt 3 1 i = 3 ^ i - 1 at h
  omega

/-- Concrete specialization corollary at length $n = 5$ over $\mathbb{F}_9$ ($q = 9, p = 3, r = 1$):
$[1]_1 = 1$, $[2]_1 = 4$, $[3]_1 = 13$, $[4]_1 = 40$, $[5]_1 = 121$, $d_5 = d_1 = d_3 = 1$,
$d_2 = 4$, $d_4 = 8$, and $N_{(5, \ell, \sigma)} = 8$ for every $\ell \in \{1, 2, 3, 4\}$. -/
theorem example5_3_len5_counts :
    qInt 3 1 1 = 1 ∧
      qInt 3 1 2 = 4 ∧
      qInt 3 1 3 = 13 ∧
      qInt 3 1 4 = 40 ∧
      qInt 3 1 5 = 121 ∧
      Nat.gcd (qInt 3 1 5) 8 = 1 ∧
      Nat.gcd (qInt 3 1 1) 8 = 1 ∧
      Nat.gcd (qInt 3 1 2) 8 = 4 ∧
      Nat.gcd (qInt 3 1 3) 8 = 1 ∧
      Nat.gcd (qInt 3 1 4) 8 = 8 ∧
      exampleHammingClassFormula 9 3 1 5 1 = 8 ∧
      exampleHammingClassFormula 9 3 1 5 2 = 8 ∧
      exampleHammingClassFormula 9 3 1 5 3 = 8 ∧
      exampleHammingClassFormula 9 3 1 5 4 = 8 := by
  decide

private theorem qInt_three_one_mod_eight (k : ℕ) :
    qInt 3 1 k % 8 =
      if k % 4 = 0 then 0 else if k % 4 = 1 then 1 else if k % 4 = 2 then 4 else 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qInt_succ' 3 1 k]
    have hmod : (3 ^ 1 * qInt 3 1 k + 1) % 8 = (3 * (qInt 3 1 k % 8) + 1) % 8 := by omega
    rw [hmod, ih]
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with hk0 | hk1 | hk2 | hk3
    · have hk1' : (k + 1) % 4 = 1 := by omega
      simp [hk0, hk1']
    · have hk2' : (k + 1) % 4 = 2 := by omega
      simp [hk1, hk2']
    · have hk3' : (k + 1) % 4 = 3 := by omega
      simp [hk2, hk3']
    · have hk0' : (k + 1) % 4 = 0 := by omega
      simp [hk3, hk0']

/-- For every $n \in \mathbb{N}$, $\gcd([n]_1, 8) = 1$ if $n$ is odd, $4$ if $n \equiv 2 \pmod 4$,
and $8$ if $n \equiv 0 \pmod 4$. -/
theorem example5_3_gcd_qInt_eight (n : ℕ) :
    Nat.gcd (qInt 3 1 n) 8 =
      if n % 2 = 1 then 1 else if n % 4 = 2 then 4 else 8 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 8 (qInt 3 1 n), qInt_three_one_mod_eight]
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hn with h0 | h1 | h2 | h3
  · have hev : n % 2 = 0 := by omega
    simp [h0, hev]
  · have hod : n % 2 = 1 := by omega
    simp [h1, hod]
  · have hev : n % 2 = 0 := by omega
    simp [h2, hev]
  · have hod : n % 2 = 1 := by omega
    simp [h3, hod]

/-- Over $\mathbb{F}_9$ ($p = 3, r = 1$), `exampleHammingClassFormula 9 3 1 n m` equals $8$ whenever
$n$ is odd, $32$ when $n \equiv m \equiv 2 \pmod 4$, and $64$ when $n \equiv m \equiv 0 \pmod 4$. -/
theorem example5_3_subcases (n m : ℕ) :
    (n % 2 = 1 → exampleHammingClassFormula 9 3 1 n m = 8) ∧
      (n % 4 = 2 → m % 4 = 2 → exampleHammingClassFormula 9 3 1 n m = 32) ∧
      (n % 4 = 0 → m % 4 = 0 → exampleHammingClassFormula 9 3 1 n m = 64) := by
  refine ⟨fun hn ↦ ?_, fun hn hm ↦ ?_, fun hn hm ↦ ?_⟩
  · rw [exampleHammingClassFormula_apply, example5_3_gcd_qInt_eight n, example5_3_gcd_qInt_eight m]
    simp only [hn, ↓reduceIte]
    by_cases hm1 : m % 2 = 1
    · simp [hm1]
    · by_cases hm2 : m % 4 = 2
      · simp only [hm1, hm2, ↓reduceIte]; decide
      · simp [hm1, hm2]
  · have hn2 : n % 2 ≠ 1 := by omega
    have hm2 : m % 2 ≠ 1 := by omega
    rw [exampleHammingClassFormula_apply, example5_3_gcd_qInt_eight n, example5_3_gcd_qInt_eight m]
    simp [hn2, hm2, hn, hm]
  · have hn2 : n % 2 ≠ 1 := by omega
    have hm2 : m % 2 ≠ 1 := by omega
    have hn4 : n % 4 ≠ 2 := by omega
    have hm4 : m % 4 ≠ 2 := by omega
    rw [exampleHammingClassFormula_apply, example5_3_gcd_qInt_eight n, example5_3_gcd_qInt_eight m]
    simp [hn2, hm2, hn4, hm4]

/-- Over $F = \mathrm{GaloisField}\ 3\ 2$ with $\sigma = \mathrm{Frob}_{\mathbb{F}_3}$ and primitive
$\xi \in F^\times$, $|(F^\times \times F^\times) \⧸ H_{\ell,\sigma}|$ equals
`exampleHammingClassFormula 9 3 1 n (n - ℓ)`. -/
theorem example5_3_galoisField_quotient_card (n ℓ : ℕ) {ξ : (GaloisField 3 2)ˣ}
    (horder : orderOf ξ = 8) :
    let F := GaloisField 3 2
    let σ := FiniteField.frobeniusAlgHom (ZMod 3) F
    Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ n ℓ ξ) =
      exampleHammingClassFormula 9 3 1 n (n - ℓ) := by
  simpa using card_quotient_hammingTrinomialSubgroup_galoisField 3 2 1 n ℓ two_ne_zero horder

/-- Unique-representative characterizations on $F = \mathrm{GaloisField}\ 3\ 2$ for
$\sigma = \mathrm{Frob}_{\mathbb{F}_3}$, $0 < \ell < n$, primitive $\xi \in F^\times$
($\mathrm{orderOf}(\xi) = 8$), and any $a \in F^\times \times F^\times$:
1. $n$ odd, $\ell$ odd, $n - \ell \equiv 2 \pmod 4$: unique $(\xi^{h [n]_1}, \xi^j)$ with $j < 4$,
   $h < 2$;
2. $n$ odd, $\ell$ odd, $n - \ell \equiv 0 \pmod 4$: unique $(1, \xi^j)$ with $j < 8$;
3. $n$ odd, $\ell$ even: unique $(\xi^{h [n]_1}, 1)$ with $h < 8$;
4. $n \equiv 2 \pmod 4$, $n - \ell \equiv 2 \pmod 4$: unique $(\xi^{i + h [n]_1}, \xi^j)$ with
   $i < 4$, $j < 4$, $h < 2$;
5. $n \equiv 0 \pmod 4$, $n - \ell \equiv 0 \pmod 4$: unique $(\xi^i, \xi^j)$ with $i, j < 8$. -/
theorem example5_3_galoisField_reps {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ξ : (GaloisField 3 2)ˣ} (horder : orderOf ξ = 8)
    (a : (GaloisField 3 2)ˣ × (GaloisField 3 2)ˣ) :
    let F := GaloisField 3 2
    let _ := Classical.decEq F
    let σ := FiniteField.frobeniusAlgHom (ZMod 3) F
    (n % 2 = 1 → ℓ % 2 = 1 → (n - ℓ) % 4 = 2 →
      ∃! jh : Fin 4 × Fin 2,
        IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ ((jh.2 : ℕ) * qInt 3 1 n), ξ ^ (jh.1 : ℕ))) ∧
    (n % 2 = 1 → ℓ % 2 = 1 → (n - ℓ) % 4 = 0 →
      ∃! j : Fin 8, IsHammingTrinomialEquiv σ h0 hℓ a (1, ξ ^ (j : ℕ))) ∧
    (n % 2 = 1 → ℓ % 2 = 0 →
      ∃! h : Fin 8, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ ((h : ℕ) * qInt 3 1 n), 1)) ∧
    (n % 4 = 2 → (n - ℓ) % 4 = 2 →
      ∃! ijh : Fin 4 × Fin 4 × Fin 2,
        IsHammingTrinomialEquiv σ h0 hℓ a
          (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt 3 1 n), ξ ^ (ijh.2.1 : ℕ))) ∧
    (n % 4 = 0 → (n - ℓ) % 4 = 0 →
      ∃! ij : Fin 8 × Fin 8,
        IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ (ij.1 : ℕ), ξ ^ (ij.2 : ℕ))) := by
  intro F _ σ
  have hrep := existsUnique_hammingTrinomialEquiv_galoisField 3 2 1 two_ne_zero h0 hℓ horder a
  have hσ1 : (FiniteField.frobeniusAlgHom (ZMod 3) F) ^ 1 = σ := pow_one _
  dsimp only at hrep
  rw [hσ1, show 3 ^ 2 - 1 = 8 by decide] at hrep
  refine ⟨fun hn hℓ1 hm2 ↦ ?_, fun hn hℓ1 hm0 ↦ ?_, fun hn hℓ0 ↦ ?_, fun hn2 hm2 ↦ ?_,
    fun hn0 hm0 ↦ ?_⟩
  · have hd0 : Nat.gcd (qInt 3 1 n) 8 = 1 := by simp [example5_3_gcd_qInt_eight, hn]
    have hm_ev : (n - ℓ) % 2 ≠ 1 := by omega
    have hdℓ : Nat.gcd (qInt 3 1 (n - ℓ)) 8 = 4 := by
      simp [example5_3_gcd_qInt_eight, hm_ev, hm2]
    rw [hd0, hdℓ, show Nat.gcd (8 / 1) (8 / 4) = 2 by decide] at hrep
    simpa using existsUnique_fin3_second_third hrep
  · have hd0 : Nat.gcd (qInt 3 1 n) 8 = 1 := by simp [example5_3_gcd_qInt_eight, hn]
    have hm_ev : (n - ℓ) % 2 ≠ 1 := by omega
    have hm_ne2 : (n - ℓ) % 4 ≠ 2 := by omega
    have hdℓ : Nat.gcd (qInt 3 1 (n - ℓ)) 8 = 8 := by
      simp [example5_3_gcd_qInt_eight, hm_ev, hm_ne2]
    rw [hd0, hdℓ, show Nat.gcd (8 / 1) (8 / 8) = 1 by decide] at hrep
    simpa using existsUnique_fin3_second hrep
  · have hd0 : Nat.gcd (qInt 3 1 n) 8 = 1 := by simp [example5_3_gcd_qInt_eight, hn]
    have hm_od : (n - ℓ) % 2 = 1 := by omega
    have hdℓ : Nat.gcd (qInt 3 1 (n - ℓ)) 8 = 1 := by simp [example5_3_gcd_qInt_eight, hm_od]
    rw [hd0, hdℓ, show Nat.gcd (8 / 1) (8 / 1) = 8 by decide] at hrep
    simpa using existsUnique_fin3_third hrep
  · have hn_ev : n % 2 ≠ 1 := by omega
    have hm_ev : (n - ℓ) % 2 ≠ 1 := by omega
    have hd0 : Nat.gcd (qInt 3 1 n) 8 = 4 := by
      simp [example5_3_gcd_qInt_eight, hn_ev, hn2]
    have hdℓ : Nat.gcd (qInt 3 1 (n - ℓ)) 8 = 4 := by
      simp [example5_3_gcd_qInt_eight, hm_ev, hm2]
    rw [hd0, hdℓ, show Nat.gcd (8 / 4) (8 / 4) = 2 by decide] at hrep
    exact hrep
  · have hn_ev : n % 2 ≠ 1 := by omega
    have hm_ev : (n - ℓ) % 2 ≠ 1 := by omega
    have hn_ne2 : n % 4 ≠ 2 := by omega
    have hm_ne2 : (n - ℓ) % 4 ≠ 2 := by omega
    have hd0 : Nat.gcd (qInt 3 1 n) 8 = 8 := by
      simp [example5_3_gcd_qInt_eight, hn_ev, hn_ne2]
    have hdℓ : Nat.gcd (qInt 3 1 (n - ℓ)) 8 = 8 := by
      simp [example5_3_gcd_qInt_eight, hm_ev, hm_ne2]
    rw [hd0, hdℓ, show Nat.gcd (8 / 8) (8 / 8) = 1 by decide] at hrep
    simpa using existsUnique_fin3_first_second hrep

/-- On $F = \mathrm{GaloisField}\ 3\ 2$ with $\sigma = \mathrm{Frob}_{\mathbb{F}_3}$ (order
$\mu = 2$) and central trinomial lengths $n = 4, \ell = 2$, both $(1, 1)$ and $(1, -1)$ have
entries in `fixedSubfield σ`, yet they are Hamming $(4, 2, \sigma)$-equivalent via any primitive
$\xi \in F^\times$, while `centralTrinomialClassCount 3 4 2 = 4` and
`centralTrinomialClassCount 3 (4 / 2) (2 / 2) = 2`. -/
theorem remark_4_6_galoisField_3_2_equiv
    {ξ : (GaloisField 3 2)ˣ} (horder : orderOf ξ = 8) :
    let F := GaloisField 3 2
    let _ := Classical.decEq F
    let σ := FiniteField.frobeniusAlgHom (ZMod 3) F
    (-1 : F) ∈ fixedSubfield σ ∧
      IsHammingTrinomialEquiv σ (by decide : 0 < 2) (by decide : 2 < 4) (1, 1) (1, -1) ∧
      centralTrinomialClassCount 3 4 2 = 4 ∧
      centralTrinomialClassCount 3 (4 / 2) (2 / 2) = 2 := by
  intro F _ σ
  have hσ : ∀ a : F, σ a = a ^ (3 ^ 1) := fun a ↦ by
    have h := frobeniusAlgHom_pow_galoisField_apply 3 2 1 a; rwa [pow_one] at h
  have hfix_neg1 : (-1 : F) ∈ fixedSubfield σ := Subfield.neg_mem _ (Subfield.one_mem _)
  have hpow8 : ξ ^ 8 = 1 := by rw [← horder, pow_orderOf_eq_one]
  have hxi4_ne_one : ξ ^ 4 ≠ 1 := fun h ↦ by
    have hdvd : 8 ∣ 4 := horder ▸ orderOf_dvd_of_pow_eq_one h; omega
  have hxi4_sq : (ξ ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hpow8
  have hxi4_neg1 : (ξ ^ 4 : Fˣ) = -1 := by
    have hmul : ((ξ ^ 4 : Fˣ) : F) ^ 2 - 1 = 0 := by
      simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mpr (congrArg Units.val hxi4_sq)
    have hfac : (((ξ ^ 4 : Fˣ) : F) - 1) * (((ξ ^ 4 : Fˣ) : F) + 1) = 0 := by
      linear_combination hmul
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (Units.ext (sub_eq_zero.mp h1)) hxi4_ne_one
    · exact Units.ext (eq_neg_of_add_eq_zero_left h2)
  refine ⟨hfix_neg1, ?_, by decide, by decide⟩
  rw [isHammingTrinomialEquiv_iff_exists_norm]
  refine ⟨ξ, ?_, ?_⟩
  · rw [Units.val_one, one_mul, normPower_frobeniusPow_eq_pow_qInt σ hσ]
    change (ξ : F) ^ 40 = 1
    have h40 : (ξ : F) ^ 40 = ((ξ ^ 8 : Fˣ) : F) ^ 5 := by
      simp only [Units.val_pow_eq_pow_val]; ring
    rw [h40, hpow8]; simp
  · rw [Units.val_one, one_mul, iterate_frobeniusPow σ hσ,
      normPower_frobeniusPow_eq_pow_qInt σ hσ, ← pow_mul]
    rw [show 3 ^ (1 * 2) * qInt 3 1 (4 - 2) = 36 by decide]
    have h36 : (ξ : F) ^ 36 = ((ξ ^ 8 : Fˣ) : F) ^ 4 * ((ξ ^ 4 : Fˣ) : F) := by
      simp only [Units.val_pow_eq_pow_val]; ring
    rw [h36, hpow8, hxi4_neg1]; simp

/-- Over $F = \mathrm{GaloisField}\ 3\ 2$ ($\sigma = \mathrm{Frob}_{\mathbb{F}_3}$, primitive
$\xi \in F^\times$):
1. Whenever $n$ and $\ell$ are odd ($\ell < n$), $\gcd([n - \ell]_1, 8) \ne 1$.
2. At both $(n, \ell) = (5, 1)$ and $(n, \ell) = (3, 1)$, $(1, \xi)$ is not Hamming
   $(n, 1, \sigma)$-equivalent to $(\xi^{i [n]_1}, 1)$ for any $i \in \mathbb{N}$.
3. At $n = 6, \ell = 4$, $|(F^\times \times F^\times) \⧸ H_{4,\sigma}| = 32 \ne 16$ and
   $d = \gcd(8 / d_0, 8 / d_4) = 2$. -/
theorem example5_3_errata_counterexamples
    {ξ : (GaloisField 3 2)ˣ} (horder : orderOf ξ = 8) :
    let F := GaloisField 3 2
    let _ := Classical.decEq F
    let σ := FiniteField.frobeniusAlgHom (ZMod 3) F
    (∀ n ℓ : ℕ, ℓ < n → n % 2 = 1 → ℓ % 2 = 1 → Nat.gcd (qInt 3 1 (n - ℓ)) 8 ≠ 1) ∧
      (∀ i : ℕ, ¬ IsHammingTrinomialEquiv σ (by decide : 0 < 1) (by decide : 1 < 5)
        (1, ξ) (ξ ^ (i * qInt 3 1 5), 1)) ∧
      (∀ i : ℕ, ¬ IsHammingTrinomialEquiv σ (by decide : 0 < 1) (by decide : 1 < 3)
        (1, ξ) (ξ ^ (i * qInt 3 1 3), 1)) ∧
      (Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ 6 4 ξ) = 32 ∧ 32 ≠ 16 ∧
        Nat.gcd (8 / Nat.gcd (qInt 3 1 6) 8) (8 / Nat.gcd (qInt 3 1 (6 - 4)) 8) = 2) := by
  intro F _ σ
  let _ := Fintype.ofFinite Fˣ
  have hσ : ∀ a : F, σ a = a ^ (3 ^ 1) := fun a ↦ by
    have h := frobeniusAlgHom_pow_galoisField_apply 3 2 1 a; rwa [pow_one] at h
  have hpow8 : ∀ α : Fˣ, α ^ 8 = 1 := fun α ↦ by
    have h := pow_card_eq_one (x := α)
    rwa [← Nat.card_eq_fintype_card, galoisField_units_card 3 2 two_ne_zero] at h
  refine ⟨fun n ℓ hℓ hn hℓ_odd ↦ ?_, fun i heq ↦ ?_, fun i heq ↦ ?_, ?_⟩
  · rw [example5_3_gcd_qInt_eight]
    have hev : (n - ℓ) % 2 ≠ 1 := by omega
    simp only [hev, ↓reduceIte]; split_ifs <;> omega
  · obtain ⟨α, _, haℓ⟩ := (isHammingTrinomialEquiv_iff_exists_norm σ _ _ _ _).mp heq
    dsimp only at haℓ
    have hnorm : normPower σ 0 ((σ : F → F)^[1] (α : F)) (5 - 1) = 1 := by
      rw [iterate_frobeniusPow σ hσ, normPower_frobeniusPow_eq_pow_qInt σ hσ, ← pow_mul,
        show 3 ^ (1 * 1) * qInt 3 1 (5 - 1) = 8 * 15 by decide, pow_mul]
      have h8 : (α : F) ^ 8 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hpow8 α)
      rw [h8, one_pow]
    rw [hnorm, mul_one, Units.val_one] at haℓ
    have hξ1 : ξ = 1 := Units.ext haℓ
    rw [hξ1, orderOf_one] at horder; omega
  · obtain ⟨α, _, haℓ⟩ := (isHammingTrinomialEquiv_iff_exists_norm σ _ _ _ _).mp heq
    dsimp only at haℓ; rw [Units.val_one] at haℓ
    have hnorm2 : (normPower σ 0 ((σ : F → F)^[1] (α : F)) (3 - 1)) ^ 2 = 1 := by
      rw [iterate_frobeniusPow σ hσ, normPower_frobeniusPow_eq_pow_qInt σ hσ, ← pow_mul, ← pow_mul,
        show 3 ^ (1 * 1) * (qInt 3 1 (3 - 1) * 2) = 8 * 3 by decide, pow_mul]
      have h8 : (α : F) ^ 8 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hpow8 α)
      rw [h8, one_pow]
    have hξ2 : ξ ^ 2 = 1 := by
      apply Units.ext
      have hsq : ((ξ : F) * normPower σ 0 ((σ : F → F)^[1] (α : F)) (3 - 1)) ^ 2 = 1 ^ 2 := by
        rw [haℓ]
      rw [mul_pow, hnorm2, mul_one, one_pow] at hsq
      simpa [Units.val_pow_eq_pow_val] using hsq
    have hdvd : 8 ∣ 2 := horder ▸ orderOf_dvd_of_pow_eq_one hξ2; omega
  · have hq := example5_3_galoisField_quotient_card 6 4 horder
    change Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ 6 4 ξ) = 32 at hq
    exact ⟨hq, by decide, by decide⟩

end Example5_3

end Papers.arxiv_2507_17571
