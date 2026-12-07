module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhay Benmoussa, "Normal Ordering and
   Bessel Numbers with Integral Operators", arXiv:2511.09817, https://arxiv.org/abs/2511.09817v2.
   Original paper copyright (c) 2025-2026 Abdelhay Benmoussa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2511_09817.Defs

/-!
# Mansour–Schork Generalized Stirling Numbers and Normal Ordering

This module formalizes the algebraic and combinatorial generalization in Sections 1 and 4 of
Abdelhay Benmoussa, *Normal Ordering and Bessel Numbers with Integral Operators*
(`arXiv:2511.09817`, `bnmssa3.tex`, lines 60–63 and 197–277),
strictly inside `namespace Papers.arxiv_2511_09817` and building on the shared definitions
`mansourSchork`, `IsMansourSchorkPair`, `MansourSchorkAlgebra`, `MansourSchorkAlgebra.U`, and
`MansourSchorkAlgebra.V` from `Papers.arxiv_2511_09817.Defs` (backed by the canonical generalized
$q$-Weyl algebra `QWeylAlgebra` from `PaperLib.RingTheory.QWeylAlgebra.Basic`):

1. **Mansour–Schork generalized Stirling numbers**: triangular recurrences, vanishing and diagonal
   evaluations, ring-homomorphism functoriality (`map_mansourSchork`), homogeneity scaling, and
   exact specializations to Stirling numbers of both kinds and Bessel numbers of both kinds.
2. **Mansour–Schork operator pairs and normal ordering**: power commutation identities, general
   normal ordering of $(v u)^n$ in arbitrary associative `R`-algebras, the $(s, h) = (2, -1)$
   Bessel specialization, the abstract Weyl identity, and the polynomial-differential Weyl
   corollary `weyl_mulX_derivative_pow` for $(X \frac{d}{dX})^n$.
3. **Universal Mansour–Schork algebra $\mathscr{A}_{s; h}$**: defining commutation relations,
   universal property equivalence `MansourSchorkAlgebra.lift` delegated to `QWeylAlgebra.lift`,
   normal ordering of $(V U)^n$, inherited nontriviality from `QWeylAlgebra.instNontrivial`, and
   PBW-coefficient non-commutativity (`QWeylAlgebra.pbwCoeff`) whenever $h \neq 0$.

## Main declarations

- `mansourSchork_succ_left`, `mansourSchork_succ_left_of_le`, `mansourSchork_eq_zero_of_lt`,
  `mansourSchork_self`, `mansourSchork_one_one`, `map_mansourSchork`, `mansourSchork_eq_pow_mul`:
  recurrences, diagonal values, ring-homomorphism functoriality, and $h$-homogeneity for
  `mansourSchork`.
- `mansourSchork_zero_one`, `mansourSchork_one_one_param`, `mansourSchork_two_one`,
  `mansourSchork_two_neg_one`, `mansourSchork_two_neg_one_eq_besselNumber`: specializations to
  `Nat.stirlingSecond`, `Nat.stirlingFirst`, `Nat.besselFirst`, and `Nat.besselNumber`.
- `IsMansourSchorkPair.u_mul_v_eq`, `IsMansourSchorkPair.map`, `IsMansourSchorkPair.u_pow_mul_v`,
  `IsMansourSchorkPair.u_pow_mul_v_mul_u`, `IsMansourSchorkPair.v_mul_u_pow`,
  `IsMansourSchorkPair.v_mul_u_pow_two_neg_one`, `v_mul_u_pow_eq_sum_stirlingSecond`,
  `derivative_mul_mulX_sub_mulX_mul_derivative`, `weyl_mulX_derivative_pow`: normal ordering of
  $(v u)^n$ in arbitrary algebras and for $(X \frac{d}{dX})^n$ on `R[X]`.
- `MansourSchorkAlgebra.isMansourSchorkPair_U_V`, `MansourSchorkAlgebra.U_mul_V_sub_V_mul_U`,
  `MansourSchorkAlgebra.U_mul_V_eq`, `MansourSchorkAlgebra.lift`,
  `MansourSchorkAlgebra.lift_def`, `MansourSchorkAlgebra.lift_U`, `MansourSchorkAlgebra.lift_V`,
  `MansourSchorkAlgebra.lift_symm_apply`, `MansourSchorkAlgebra.algHom_ext`,
  `MansourSchorkAlgebra.algHom_ext_iff`, `MansourSchorkAlgebra.induction_on`,
  `MansourSchorkAlgebra.adjoin_U_V_eq_top`: universal property and generation of
  $\mathscr{A}_{s; h}$ via `QWeylAlgebra`.
- `MansourSchorkAlgebra.V_mul_U_pow`, `MansourSchorkAlgebra.V_mul_U_pow_complex`,
  `MansourSchorkAlgebra.V_mul_U_pow_two_neg_one`: normal ordering of $(V U)^n$ in
  $\mathscr{A}_{s; h}$.
- `MansourSchorkAlgebra.nontrivial`, `MansourSchorkAlgebra.U_mul_V_ne_V_mul_U`,
  `MansourSchorkAlgebra.U_mul_V_eq_V_mul_U_iff`, `MansourSchorkAlgebra.U_mul_V_ne_V_mul_U_complex`:
  nontriviality (inherited from `QWeylAlgebra.instNontrivial`) and exact PBW non-commutativity
  criterion.

## Source correspondence

- `bnmssa3.tex`, Section 1 (lines 60–63): classical Stirling
  normal-ordering identity `v_mul_u_pow_eq_sum_stirlingSecond`, its polynomial-differential
  realization `weyl_mulX_derivative_pow` for $(X \frac{d}{dX})^n$, and parameter specialization
  `mansourSchork_zero_one`.
- `bnmssa3.tex`, Section 4 (lines 198–207): universal algebra
  presentation `MansourSchorkAlgebra` (defined in `Defs.lean` via `QWeylAlgebra`),
  `IsMansourSchorkPair`, `MansourSchorkAlgebra.nontrivial`,
  `MansourSchorkAlgebra.U_mul_V_ne_V_mul_U`, and the $(s, h) = (2, -1)$ Bessel specialization
  `mansourSchork_two_neg_one_eq_besselNumber`, `IsMansourSchorkPair.v_mul_u_pow_two_neg_one`,
  `MansourSchorkAlgebra.V_mul_U_pow_two_neg_one`.
- `bnmssa3.tex`, Section 4 Theorem and Proof (lines 209–276):
  `mansourSchork_one_one`, `mansourSchork_succ_left`, `mansourSchork_succ_left_of_le`,
  `IsMansourSchorkPair.u_pow_mul_v`, `IsMansourSchorkPair.u_pow_mul_v_mul_u`,
  `IsMansourSchorkPair.v_mul_u_pow`, `MansourSchorkAlgebra.V_mul_U_pow`,
  `MansourSchorkAlgebra.V_mul_U_pow_complex`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2511_09817

open PaperLib

public section

open scoped Polynomial

section MansourSchorkNumbers

variable {R : Type*} [CommRing R]

/-- Two-term triangular recurrence for `mansourSchork` at `(n + 1, k)` for `1 ≤ k` over
`[CommRing R]`:
$\mathfrak{S}_{s; h}(n + 1, k) = \mathfrak{S}_{s; h}(n, k - 1) +
h (k + s (n - k)) \mathfrak{S}_{s; h}(n, k)$. -/
theorem mansourSchork_succ_left (s : ℕ) (h : R) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    mansourSchork s h (n + 1) k =
      mansourSchork s h n (k - 1) +
        h * ((k : R) + (s : R) * ((n : R) - (k : R))) * mansourSchork s h n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, mansourSchork_succ_succ]
  push_cast
  ring

/-- Natural-number cast form of the `mansourSchork` triangular recurrence over `[CommRing R]` when
`1 ≤ k` and `k ≤ n`: the linear factor equals `((k + s * (n - k) : ℕ) : R)`. -/
theorem mansourSchork_succ_left_of_le (s : ℕ) (h : R) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    mansourSchork s h (n + 1) k =
      mansourSchork s h n (k - 1) +
        h * ((k + s * (n - k) : ℕ) : R) * mansourSchork s h n k := by
  rw [mansourSchork_succ_left s h n hk]
  push_cast [hkn]
  ring

/-- Above-diagonal vanishing: $\mathfrak{S}_{s; h}(n, k) = 0$ whenever `n < k` over
`[CommRing R]`. -/
theorem mansourSchork_eq_zero_of_lt (s : ℕ) (h : R) {n k : ℕ} (hnk : n < k) :
    mansourSchork s h n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hnk
    exact mansourSchork_zero_succ s h j
  | succ n ih =>
    rcases k with _ | k
    · omega
    · rw [mansourSchork_succ_succ, ih (Nat.lt_of_succ_lt_succ hnk),
        ih (Nat.lt_of_succ_lt hnk), mul_zero, add_zero]

/-- Main-diagonal evaluation $\mathfrak{S}_{s; h}(n, n) = 1$ for all `n : ℕ` over
`[CommRing R]`. -/
@[simp, grind =]
theorem mansourSchork_self (s : ℕ) (h : R) (n : ℕ) :
    mansourSchork s h n n = 1 := by
  induction n with
  | zero => exact mansourSchork_zero_zero s h
  | succ n ih =>
    rw [mansourSchork_succ_succ, ih, mansourSchork_eq_zero_of_lt s h (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- Base-case diagonal identity $\mathfrak{S}_{s; h}(1, 1) = 1$ over `[CommRing R]`. -/
theorem mansourSchork_one_one (s : ℕ) (h : R) :
    mansourSchork s h 1 1 = 1 :=
  mansourSchork_self s h 1

/-- Any ring homomorphism `f : R →+* S` between commutative rings maps
$\mathfrak{S}_{s; h}(n, k)$ to $\mathfrak{S}_{s; f(h)}(n, k)$. -/
theorem map_mansourSchork {S : Type*} [CommRing S] (f : R →+* S)
    (s : ℕ) (h : R) (n k : ℕ) :
    f (mansourSchork s h n k) = mansourSchork s (f h) n k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · simp only [mansourSchork_succ_succ, map_add, map_mul, map_sub, map_natCast, map_one, ih]

/-- Homogeneity scaling in `h` over `[CommRing R]`:
$\mathfrak{S}_{s; h}(n, k) = h^{n - k} \mathfrak{S}_{s; 1}(n, k)$ for all `n k : ℕ`. -/
theorem mansourSchork_eq_pow_mul (s : ℕ) (h : R) (n k : ℕ) :
    mansourSchork s h n k = h ^ (n - k) * mansourSchork s (1 : R) n k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [mansourSchork_eq_zero_of_lt s h (Nat.succ_lt_succ hlt),
          mansourSchork_eq_zero_of_lt s (1 : R) (Nat.succ_lt_succ hlt), mul_zero]
      · simp
      · rw [mansourSchork_succ_succ, mansourSchork_succ_succ, ih k, ih (k + 1),
          Nat.succ_sub_succ_eq_sub, show n - k = n - (k + 1) + 1 by omega, pow_succ]
        ring

/-- At `(s, h) = (0, 1)`, `mansourSchork` coincides with the Stirling numbers of the second kind
`Nat.stirlingSecond` cast to `[CommRing R]`. -/
theorem mansourSchork_zero_one (n k : ℕ) :
    mansourSchork 0 (1 : R) n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [mansourSchork_succ_succ, Nat.stirlingSecond_succ_succ, ih k, ih (k + 1)]; push_cast; ring

/-- At `(s, h) = (1, 1)`, `mansourSchork` coincides with the unsigned Stirling numbers of the first
kind `Nat.stirlingFirst` cast to `[CommRing R]`. -/
theorem mansourSchork_one_one_param (n k : ℕ) :
    mansourSchork 1 (1 : R) n k = (Nat.stirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [mansourSchork_succ_succ, Nat.stirlingFirst_succ_succ, ih k, ih (k + 1)]; push_cast; ring

private lemma mansourSchork_two_one_int (n k : ℕ) :
    mansourSchork 2 (1 : ℤ) n k = (Nat.besselFirst n k : ℤ) := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [mansourSchork_succ_succ, ih k, ih (k + 1), Nat.cast_besselFirst_succ_succ]
      push_cast; ring

/-- At `(s, h) = (2, 1)`, `mansourSchork` coincides with the Bessel numbers of the first kind
`Nat.besselFirst` (OEIS A001497) cast to `[CommRing R]`. -/
theorem mansourSchork_two_one (n k : ℕ) :
    mansourSchork 2 (1 : R) n k = (Nat.besselFirst n k : R) := by
  have hmap := map_mansourSchork (Int.castRingHom R) 2 (1 : ℤ) n k
  rw [mansourSchork_two_one_int] at hmap
  simpa using hmap.symm

/-- At `(s, h) = (2, -1)`, `mansourSchork` equals the signed Bessel numbers of the first kind
$(-1)^{n - k} B(n, k)$ over `[CommRing R]`. -/
theorem mansourSchork_two_neg_one (n k : ℕ) :
    mansourSchork 2 (-1 : R) n k = (-1 : R) ^ (n - k) * (Nat.besselFirst n k : R) := by
  rw [mansourSchork_eq_pow_mul, mansourSchork_two_one]

/-- On `1 ≤ k ≤ n`, the Mansour–Schork specialization $\mathfrak{S}_{2; -1}(n, k)$ equals the
signed classical Bessel number $(-1)^{n - k} a(n - 1, n - k)$ over `[CommRing R]`. -/
theorem mansourSchork_two_neg_one_eq_besselNumber {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mansourSchork 2 (-1 : R) n k =
      (-1 : R) ^ (n - k) * (Nat.besselNumber (n - 1) (n - k) : R) := by
  rw [mansourSchork_two_neg_one, Nat.besselFirst_eq_besselNumber hk1 hkn]

end MansourSchorkNumbers

section MansourSchorkPair

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace IsMansourSchorkPair

/-- Reordered commutation relation $u v = v u + h \cdot u^s$ for a Mansour–Schork pair in an
`R`-algebra `A`. -/
theorem u_mul_v_eq {s : ℕ} {h : R} {u v : A} (hp : IsMansourSchorkPair s h u v) :
    u * v = v * u + h • u ^ s :=
  (sub_eq_iff_eq_add.mp (isMansourSchorkPair_iff.mp hp)).trans (add_comm _ _)

/-- Any `R`-algebra homomorphism `φ : A →ₐ[R] B` pushes a Mansour–Schork pair forward to a
Mansour–Schork pair with the same parameters `(s, h)`. -/
theorem map {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B) {s : ℕ} {h : R} {u v : A}
    (hp : IsMansourSchorkPair s h u v) :
    IsMansourSchorkPair s h (φ u) (φ v) :=
  IsQWeylPair.map φ hp

private lemma u_pow_succ_mul_v {s : ℕ} {h : R} {u v : A} (hp : IsMansourSchorkPair s h u v)
    (k : ℕ) :
    u ^ (k + 1) * v = v * u ^ (k + 1) + (((k + 1 : ℕ) : R) * h) • u ^ (k + s) := by
  induction k with
  | zero => simp [hp.u_mul_v_eq]
  | succ k ih =>
    calc
      u ^ (k + 2) * v
        = u * (u ^ (k + 1) * v) := by rw [pow_succ', mul_assoc]
      _ = u * (v * u ^ (k + 1) + (((k + 1 : ℕ) : R) * h) • u ^ (k + s)) := by rw [ih]
      _ = (u * v) * u ^ (k + 1) + (((k + 1 : ℕ) : R) * h) • (u * u ^ (k + s)) := by
            rw [mul_add, mul_assoc, mul_smul_comm]
      _ = (v * u + h • u ^ s) * u ^ (k + 1) + (((k + 1 : ℕ) : R) * h) • u ^ (k + 1 + s) := by
            rw [hp.u_mul_v_eq, ← pow_succ', show k + s + 1 = k + 1 + s by omega]
      _ = v * u ^ (k + 2) + h • u ^ (k + 1 + s) +
            (((k + 1 : ℕ) : R) * h) • u ^ (k + 1 + s) := by
            rw [add_mul, mul_assoc, ← pow_succ', smul_mul_assoc, ← pow_add,
              show s + (k + 1) = k + 1 + s by omega]
      _ = v * u ^ (k + 2) + (h + ((k + 1 : ℕ) : R) * h) • u ^ (k + 1 + s) := by
            rw [add_assoc, ← add_smul]
      _ = v * u ^ (k + 2) + (((k + 2 : ℕ) : R) * h) • u ^ (k + 1 + s) := by
            congr 2; push_cast; ring

/-- Power commutation identity $u^m v = v u^m + (m h) \cdot u^{m + s - 1}$ for `1 ≤ m` in an
`R`-algebra `A`. -/
theorem u_pow_mul_v {s : ℕ} {h : R} {u v : A} (hp : IsMansourSchorkPair s h u v)
    {m : ℕ} (hm : 1 ≤ m) :
    u ^ m * v = v * u ^ m + ((m : R) * h) • u ^ (m + s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 1 + s - 1 = k + s by omega]
  exact hp.u_pow_succ_mul_v k

/-- Right-multiplied power commutation identity
$u^m v u = v u^{m + 1} + (h m) \cdot u^{m + s}$ valid for all `m : ℕ` in an `R`-algebra `A`. -/
theorem u_pow_mul_v_mul_u {s : ℕ} {h : R} {u v : A} (hp : IsMansourSchorkPair s h u v)
    (m : ℕ) :
    u ^ m * v * u = v * u ^ (m + 1) + (h * (m : R)) • u ^ (m + s) := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp
  · calc
      u ^ m * v * u
        = (v * u ^ m + ((m : R) * h) • u ^ (m + s - 1)) * u := by rw [hp.u_pow_mul_v hm]
      _ = v * (u ^ m * u) + ((m : R) * h) • (u ^ (m + s - 1) * u) := by
            rw [add_mul, mul_assoc, smul_mul_assoc]
      _ = v * u ^ (m + 1) + (h * (m : R)) • u ^ (m + s) := by
            rw [← pow_succ, ← pow_succ, show m + s - 1 + 1 = m + s by omega, mul_comm (m : R) h]

/-- Normal-ordering formula for $(v u)^n$ in any `R`-algebra `A` (`[CommRing R] [Ring A]
[Algebra R A]`): if `u * v - v * u = h • u ^ s` and `1 ≤ n`, then
$(v u)^n = \sum_{k = 1}^n \mathfrak{S}_{s; h}(n, k) \cdot v^k u^{s (n - k) + k}$. -/
theorem v_mul_u_pow {s : ℕ} {h : R} {u v : A} (hp : IsMansourSchorkPair s h u v)
    {n : ℕ} (hn : 1 ≤ n) :
    (v * u) ^ n =
      ∑ k ∈ Finset.Icc 1 n, mansourSchork s h n k • (v ^ k * u ^ (s * (n - k) + k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    let N := m + 1
    let T : ℕ → A := fun k ↦ v ^ k * u ^ (s * (N + 1 - k) + k)
    have hstep :
        ∀ k ∈ Finset.Icc 1 N,
          mansourSchork s h N k • (v ^ k * u ^ (s * (N - k) + k) * (v * u)) =
            mansourSchork s h N k • T (k + 1) +
              (h * ((k + s * (N - k) : ℕ) : R) * mansourSchork s h N k) • T k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hexp1 : s * (N - k) + k + 1 = s * (N + 1 - (k + 1)) + (k + 1) := by
        rw [Nat.succ_sub_succ_eq_sub, add_assoc]
      have hexp2 : s * (N - k) + k + s = s * (N + 1 - k) + k := by
        rw [show N + 1 - k = N - k + 1 by omega]; ring
      have hmul :
          v ^ k * u ^ (s * (N - k) + k) * (v * u) =
            T (k + 1) + (h * ((k + s * (N - k) : ℕ) : R)) • T k := by
        calc
          v ^ k * u ^ (s * (N - k) + k) * (v * u)
            = v ^ k * (u ^ (s * (N - k) + k) * v * u) := by simp only [mul_assoc]
          _ = v ^ k * (v * u ^ (s * (N - k) + k + 1) +
                (h * ((s * (N - k) + k : ℕ) : R)) • u ^ (s * (N - k) + k + s)) := by
                rw [hp.u_pow_mul_v_mul_u]
          _ = (v ^ k * v) * u ^ (s * (N - k) + k + 1) +
                (h * ((s * (N - k) + k : ℕ) : R)) • (v ^ k * u ^ (s * (N - k) + k + s)) := by
                rw [mul_add, mul_assoc, mul_smul_comm]
          _ = T (k + 1) + (h * ((k + s * (N - k) : ℕ) : R)) • T k := by
                rw [← pow_succ, hexp1, hexp2, show s * (N - k) + k = k + s * (N - k) by omega]
      rw [hmul, smul_add, smul_smul, mul_comm (mansourSchork s h N k)]
    have hIcc_bot : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_top : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum1 :
        (∑ k ∈ Finset.Icc 1 N, mansourSchork s h N k • T (k + 1)) =
          ∑ k ∈ Finset.Icc 1 (N + 1), mansourSchork s h N (k - 1) • T k := by
      rw [hIcc_bot, Finset.sum_insert (by simp)]
      have hzero : mansourSchork s h N (1 - 1) • T 1 = 0 := by simp [N]
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ hab ↦ by omega)
        (fun j hj ↦ by
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ ↦ by simp)
    have hsum2 :
        (∑ k ∈ Finset.Icc 1 N,
            (h * ((k + s * (N - k) : ℕ) : R) * mansourSchork s h N k) • T k) =
          ∑ k ∈ Finset.Icc 1 (N + 1),
            (h * ((k : R) + (s : R) * ((N : R) - (k : R))) * mansourSchork s h N k) • T k := by
      rw [hIcc_top, Finset.sum_insert (by simp)]
      have htop_zero :
          (h * (((N + 1 : ℕ) : R) + (s : R) * ((N : R) - ((N + 1 : ℕ) : R))) *
              mansourSchork s h N (N + 1)) • T (N + 1) = 0 := by
        rw [mansourSchork_eq_zero_of_lt s h (Nat.lt_succ_self N), mul_zero, zero_smul]
      rw [htop_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      congr 2; push_cast [hk.2]; rfl
    calc
      (v * u) ^ (N + 1)
        = (v * u) ^ N * (v * u) := pow_succ (v * u) N
      _ = (∑ k ∈ Finset.Icc 1 N, mansourSchork s h N k • (v ^ k * u ^ (s * (N - k) + k))) *
            (v * u) := by rw [ih (Nat.succ_pos m)]
      _ = ∑ k ∈ Finset.Icc 1 N,
            mansourSchork s h N k • (v ^ k * u ^ (s * (N - k) + k) * (v * u)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ smul_mul_assoc _ _ _
      _ = ∑ k ∈ Finset.Icc 1 N,
            (mansourSchork s h N k • T (k + 1) +
              (h * ((k + s * (N - k) : ℕ) : R) * mansourSchork s h N k) • T k) :=
            Finset.sum_congr rfl hstep
      _ = (∑ k ∈ Finset.Icc 1 (N + 1), mansourSchork s h N (k - 1) • T k) +
            ∑ k ∈ Finset.Icc 1 (N + 1),
              (h * ((k : R) + (s : R) * ((N : R) - (k : R))) * mansourSchork s h N k) • T k := by
            rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ = ∑ k ∈ Finset.Icc 1 (N + 1), mansourSchork s h (N + 1) k • T k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [← add_smul, ← mansourSchork_succ_left s h N hk.1]

/-- Specialization of `IsMansourSchorkPair.v_mul_u_pow` to `(s, h) = (2, -1)` (corresponding to
$u v - v u = -u^2$): for `1 ≤ n`,
$(v u)^n = \sum_{k = 0}^{n - 1} (-1)^k a(n - 1, k) \cdot v^{n - k} u^{n + k}$. -/
theorem v_mul_u_pow_two_neg_one {u v : A} (hp : IsMansourSchorkPair 2 (-1 : R) u v)
    {n : ℕ} (hn : 1 ≤ n) :
    (v * u) ^ n =
      ∑ k ∈ Finset.range n,
        ((-1 : R) ^ k * (Nat.besselNumber (n - 1) k : R)) • (v ^ (n - k) * u ^ (n + k)) := by
  rw [hp.v_mul_u_pow hn]
  refine Finset.sum_bij (fun j _ ↦ n - j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
    (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [mansourSchork_two_neg_one_eq_besselNumber hj.1 hj.2,
        show n - (n - j) = j by omega, show n + (n - j) = 2 * (n - j) + j by omega])

end IsMansourSchorkPair

end MansourSchorkPair

section WeylCorollaries

/-- Classical Weyl normal-ordering identity (`(s, h) = (0, 1)`): in any associative ring `A`
(`[Ring A]`), if `u * v - v * u = 1` and `1 ≤ n`, then
$(v u)^n = \sum_{k = 1}^n S(n, k) \cdot v^k u^k$, where $S(n, k)$ denotes the Stirling numbers of
the second kind `Nat.stirlingSecond`. -/
theorem v_mul_u_pow_eq_sum_stirlingSecond {A : Type*} [Ring A] {u v : A}
    (huv : u * v - v * u = 1) {n : ℕ} (hn : 1 ≤ n) :
    (v * u) ^ n = ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k • (v ^ k * u ^ k) := by
  have hp : IsMansourSchorkPair 0 (1 : ℤ) u v :=
    isMansourSchorkPair_iff.mpr (by simpa using huv)
  rw [hp.v_mul_u_pow hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mansourSchork_zero_one, natCast_zsmul, zero_mul, zero_add]

/-- In `Module.End R R[X]` over `[CommRing R]`, differentiation `Polynomial.derivative` and left
multiplication `LinearMap.mulLeft R Polynomial.X` satisfy the Weyl commutation relation
`u * v - v * u = 1`. -/
theorem derivative_mul_mulX_sub_mulX_mul_derivative (R : Type*) [CommRing R] :
    (Polynomial.derivative : Module.End R R[X]) * LinearMap.mulLeft R Polynomial.X -
      LinearMap.mulLeft R Polynomial.X * Polynomial.derivative = 1 := by
  apply LinearMap.ext
  intro p
  simp [mul_apply_eq_comp, Polynomial.derivative_mul]

/-- Classical polynomial-differential Weyl normal-ordering formula over `[CommRing R]`: for every
`1 ≤ n`, $(X \frac{d}{dX})^n = \sum_{k = 1}^n S(n, k) \, X^k \frac{d^k}{dX^k}$ in
`Module.End R R[X]`, where `Nat.stirlingSecond n k` are the Stirling numbers of the second
kind. -/
theorem weyl_mulX_derivative_pow (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (LinearMap.mulLeft R Polynomial.X * Polynomial.derivative) ^ n =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : Module.End R R[X]) *
          (LinearMap.mulLeft R Polynomial.X ^ k * Polynomial.derivative ^ k) := by
  simpa only [nsmul_eq_mul] using
    v_mul_u_pow_eq_sum_stirlingSecond (derivative_mul_mulX_sub_mulX_mul_derivative R) hn

end WeylCorollaries

namespace MansourSchorkAlgebra

section Presentation

variable (R : Type*) [CommRing R] (s : ℕ) (h : R) {A : Type*} [Ring A] [Algebra R A]

/-- The canonical generators `U R s h` and `V R s h` form a Mansour–Schork pair of parameters
`(s, h)` in `MansourSchorkAlgebra R s h`. -/
theorem isMansourSchorkPair_U_V :
    IsMansourSchorkPair s h (U R s h) (V R s h) :=
  QWeylAlgebra.isQWeylPair_X_D R 1 (-h) s

/-- Additive commutator relation $U V - V U = h \cdot U^s$ in `MansourSchorkAlgebra R s h` over
`[CommRing R]`. -/
theorem U_mul_V_sub_V_mul_U :
    U R s h * V R s h - V R s h * U R s h = h • U R s h ^ s :=
  isMansourSchorkPair_iff.mp (isMansourSchorkPair_U_V R s h)

/-- In `MansourSchorkAlgebra R s h` over `[CommRing R]`, the canonical generators `U R s h` and
`V R s h` satisfy $U V = V U + h \cdot U^s$. -/
theorem U_mul_V_eq :
    U R s h * V R s h = V R s h * U R s h + h • U R s h ^ s :=
  (isMansourSchorkPair_U_V R s h).u_mul_v_eq

variable {R s h}

variable (R s h) in
/-- Universal property of `MansourSchorkAlgebra R s h` (`[CommRing R] [Ring A] [Algebra R A]`):
`R`-algebra homomorphisms $\mathscr{A}_{s; h} \to A$ are in canonical bijection with
Mansour–Schork pairs `(u, v)` of parameters `(s, h)` in `A`, delegated to `QWeylAlgebra.lift`. -/
abbrev lift :
    {p : A × A // IsMansourSchorkPair s h p.1 p.2} ≃ (MansourSchorkAlgebra R s h →ₐ[R] A) :=
  QWeylAlgebra.lift R 1 (-h) s

/-- Definitional formula for `MansourSchorkAlgebra.lift` in terms of `QWeylAlgebra.lift`. -/
theorem lift_def (p : {p : A × A // IsMansourSchorkPair s h p.1 p.2}) :
    lift R s h p = QWeylAlgebra.lift R 1 (-h) s p :=
  rfl

/-- Evaluating `MansourSchorkAlgebra.lift R s h p` on `U R s h` returns `p.1.1`. -/
theorem lift_U (p : {p : A × A // IsMansourSchorkPair s h p.1 p.2}) :
    lift R s h p (U R s h) = p.1.1 :=
  QWeylAlgebra.lift_X p

/-- Evaluating `MansourSchorkAlgebra.lift R s h p` on `V R s h` returns `p.1.2`. -/
theorem lift_V (p : {p : A × A // IsMansourSchorkPair s h p.1 p.2}) :
    lift R s h p (V R s h) = p.1.2 :=
  QWeylAlgebra.lift_D p

/-- Applying `(MansourSchorkAlgebra.lift R s h).symm` to an `R`-algebra homomorphism `F` extracts
the pair `(F (U R s h), F (V R s h))`. -/
theorem lift_symm_apply (F : MansourSchorkAlgebra R s h →ₐ[R] A) :
    ((lift R s h).symm F : A × A) = (F (U R s h), F (V R s h)) :=
  QWeylAlgebra.lift_symm_apply F

/-- Two `R`-algebra homomorphisms out of `MansourSchorkAlgebra R s h` are equal if they agree on
the canonical generators `U R s h` and `V R s h`. -/
theorem algHom_ext {f g : MansourSchorkAlgebra R s h →ₐ[R] A}
    (hU : f (U R s h) = g (U R s h)) (hV : f (V R s h) = g (V R s h)) : f = g :=
  QWeylAlgebra.algHom_ext hU hV

/-- Two `R`-algebra homomorphisms out of `MansourSchorkAlgebra R s h` coincide if and only if they
agree on both `U R s h` and `V R s h`. -/
theorem algHom_ext_iff {f g : MansourSchorkAlgebra R s h →ₐ[R] A} :
    f = g ↔ f (U R s h) = g (U R s h) ∧ f (V R s h) = g (V R s h) :=
  QWeylAlgebra.algHom_ext_iff

/-- Structural induction principle on `MansourSchorkAlgebra R s h` over `[CommRing R]`: a predicate
closed under scalars from `R`, the generators `U R s h` and `V R s h`, addition, and multiplication
holds on all of `MansourSchorkAlgebra R s h`. -/
theorem induction_on {motive : MansourSchorkAlgebra R s h → Prop}
    (w : MansourSchorkAlgebra R s h)
    (halg : ∀ r : R, motive (algebraMap R (MansourSchorkAlgebra R s h) r))
    (hU : motive (U R s h))
    (hV : motive (V R s h))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w :=
  QWeylAlgebra.induction_on w halg hU hV hadd hmul

variable (R s h) in
/-- Over `[CommRing R]`, the pair `{U R s h, V R s h}` generates `MansourSchorkAlgebra R s h` as an
`R`-algebra. -/
theorem adjoin_U_V_eq_top :
    Algebra.adjoin R ({U R s h, V R s h} : Set (MansourSchorkAlgebra R s h)) = ⊤ := by
  suffices ∀ w : MansourSchorkAlgebra R s h,
      w ∈ Algebra.adjoin R ({U R s h, V R s h} : Set (MansourSchorkAlgebra R s h)) from
    eq_top_iff.mpr fun w _ ↦ this w
  intro w
  induction w using QWeylAlgebra.induction_on with
  | halg r => exact Subalgebra.algebraMap_mem _ r
  | hX => exact Algebra.subset_adjoin (Set.mem_insert _ _)
  | hD => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  | hadd _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | hmul _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

end Presentation

section NormalOrdering

/-- Normal-ordered form of $(V U)^n$ in the universal Mansour–Schork algebra
`MansourSchorkAlgebra R s h` over `[CommRing R]`: for any `1 ≤ n`,
$(V U)^n = \sum_{k = 1}^n \mathfrak{S}_{s; h}(n, k) \cdot V^k U^{s (n - k) + k}$. -/
theorem V_mul_U_pow (R : Type*) [CommRing R] (s : ℕ) (h : R) {n : ℕ} (hn : 1 ≤ n) :
    (V R s h * U R s h) ^ n =
      ∑ k ∈ Finset.Icc 1 n,
        mansourSchork s h n k • (V R s h ^ k * U R s h ^ (s * (n - k) + k)) :=
  (isMansourSchorkPair_U_V R s h).v_mul_u_pow hn

/-- Normal-ordered form of $(V U)^n$ in the complex Mansour–Schork algebra
`MansourSchorkAlgebra ℂ s h`: for any `s : ℕ`, `h : ℂ`, and `1 ≤ n`,
$(V U)^n = \sum_{k = 1}^n \mathfrak{S}_{s; h}(n, k) \cdot V^k U^{s (n - k) + k}$. -/
theorem V_mul_U_pow_complex (s : ℕ) (h : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (V ℂ s h * U ℂ s h) ^ n =
      ∑ k ∈ Finset.Icc 1 n,
        mansourSchork s h n k • (V ℂ s h ^ k * U ℂ s h ^ (s * (n - k) + k)) :=
  V_mul_U_pow ℂ s h hn

/-- Normal-ordered form of $(V U)^n$ in `MansourSchorkAlgebra R 2 (-1)` over `[CommRing R]` in
terms of the classical Bessel numbers `Nat.besselNumber`: for `1 ≤ n`,
$(V U)^n = \sum_{k = 0}^{n - 1} (-1)^k a(n - 1, k) \cdot V^{n - k} U^{n + k}$. -/
theorem V_mul_U_pow_two_neg_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (V R 2 (-1) * U R 2 (-1)) ^ n =
      ∑ k ∈ Finset.range n,
        ((-1 : R) ^ k * (Nat.besselNumber (n - 1) k : R)) •
          (V R 2 (-1) ^ (n - k) * U R 2 (-1) ^ (n + k)) :=
  (isMansourSchorkPair_U_V R 2 (-1)).v_mul_u_pow_two_neg_one hn

end NormalOrdering

section Noncommutativity

/-- Over any nontrivial commutative ring `R` (`[CommRing R] [Nontrivial R]`), the universal
Mansour–Schork algebra `MansourSchorkAlgebra R s h` is nontrivial for every `s : ℕ` and `h : R`,
inherited directly from `QWeylAlgebra.instNontrivial`. -/
theorem nontrivial (R : Type*) [CommRing R] [Nontrivial R] (s : ℕ) (h : R) :
    Nontrivial (MansourSchorkAlgebra R s h) :=
  inferInstance

/-- Over `[CommRing R]`, the generators `U R s h` and `V R s h` do not commute whenever
`h ≠ 0`, proved via the PBW coefficient functional `QWeylAlgebra.pbwCoeff`. -/
theorem U_mul_V_ne_V_mul_U {R : Type*} [CommRing R] (s : ℕ) {h : R} (hh : h ≠ 0) :
    U R s h * V R s h ≠ V R s h * U R s h := by
  intro heq
  have hzero : h • (U R s h ^ s * V R s h ^ 0) = 0 := by
    rw [pow_zero, mul_one, ← U_mul_V_sub_V_mul_U, sub_eq_zero.mpr heq]
  have hcoeff := congrArg (fun w : MansourSchorkAlgebra R s h ↦ QWeylAlgebra.pbwCoeff w s 0) hzero
  rw [QWeylAlgebra.pbwCoeff_smul, QWeylAlgebra.pbwCoeff_X_pow_mul_D_pow,
    QWeylAlgebra.pbwCoeff_zero] at hcoeff
  simp only [and_self, ↓reduceIte, mul_one] at hcoeff
  exact hh hcoeff

/-- Exact commutativity criterion in `MansourSchorkAlgebra R s h` over `[CommRing R]`: the
canonical generators `U R s h` and `V R s h` commute if and only if `h = 0`. -/
theorem U_mul_V_eq_V_mul_U_iff {R : Type*} [CommRing R] (s : ℕ) (h : R) :
    U R s h * V R s h = V R s h * U R s h ↔ h = 0 := by
  refine ⟨fun heq ↦ ?_, fun hh ↦ ?_⟩
  · by_contra hh
    exact U_mul_V_ne_V_mul_U s hh heq
  · subst hh
    simpa [sub_eq_zero] using U_mul_V_sub_V_mul_U R s (0 : R)

/-- Over $\mathbb{C}$, for every `s : ℕ` and every `h ≠ 0`, `MansourSchorkAlgebra ℂ s h` is
genuinely non-commutative ($U V \neq V U$). -/
theorem U_mul_V_ne_V_mul_U_complex (s : ℕ) {h : ℂ} (hh : h ≠ 0) :
    U ℂ s h * V ℂ s h ≠ V ℂ s h * U ℂ s h :=
  U_mul_V_ne_V_mul_U s hh

end Noncommutativity

end MansourSchorkAlgebra

end

end Papers.arxiv_2511_09817
