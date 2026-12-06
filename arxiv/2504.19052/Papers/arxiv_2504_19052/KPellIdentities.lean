module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Data.Int.KPellBinet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.Polynomial.Irreducible

/-!
# Identities, Root Subdominance, and Prime-Exponent Bounds for $k$-Generalized Pell Numbers

This module formalizes the foundational definitions, recurrence identities, algebraic-number
properties, and prime-factorization exponent estimates from Section 1.1 and Section 2.1 of
Herbert Batte, *"On the Largest Prime factor of the $k$-generalized Pell numbers"*
(`arXiv:2504.19052v1`), building on `PaperLib.Data.Int.KPell` and
`PaperLib.Data.Int.KPellBinet`.

## Main declarations

- `maxPrimeFacConv`, `maxPrimeFacConv_def`, `maxPrimeFacConv_eq_natAbs_maxPrimeFac`,
  `one_le_maxPrimeFacConv`, `prime_maxPrimeFacConv`, `maxPrimeFacConv_dvd`,
  `le_maxPrimeFacConv`: greatest prime divisor $\mathcal{P}(m)$ on $\mathbb{Z}$ with the
  convention $\mathcal{P}(0) = \mathcal{P}(\pm 1) = 1$.
- `isKPellSequence_apply_three`, `kPellStdSeq_three`, `isKPellSequence_apply_four`,
  `kPellStdSeq_four`, `kPell_table_values`,
  `maxPrimeFacConv_kPellStdSeq_mem_of_le_three`, `kPellStdSeq_pos`,
  `twelve_le_kPellStdSeq`, `one_lt_natAbs_kPellStdSeq`: explicit small-index values,
  verification of all nine rows ($k = 2, \dots, 10$, $n = 1, \dots, 13$) of the initial-values
  table, small-index largest prime factor classification, and strict positivity bounds.
- `kPellStdSeq_eq_fib`, `kPellStdSeq_add_two_eq_fib_sub_one`: Kiliç's identities
  $P_n^{(k)} = F_{2n - 1}$ for $1 \le n \le k + 1$ and $P_{k+2}^{(k)} = F_{2k + 3} - 1$ for
  $k \ge 2$.
- `norm_lt_one_of_aeval_kPellCharPoly_eq_zero_of_ne`, `irreducible_kPellCharPoly`,
  `irreducible_map_rat_kPellCharPoly`, `minpoly_rat_kPellRoot`,
  `finrank_adjoin_kPellRoot`: open unit-disc subdominance of all non-dominant complex roots of
  $\Psi_k(X)$, Perron irreducibility over $\mathbb{Z}$ and $\mathbb{Q}$, minimal polynomial of
  $\alpha(k)$, and degree $[\mathbb{Q}(\alpha(k)) : \mathbb{Q}] = k$.
- `goldenRatio_sq_mul_one_sub_lt_kPellRoot`, `isKPellSequence_kPellRoot_zpow_sub_two_le`,
  `kPellRoot_zpow_sub_two_le_kPellStdSeq`, `norm_kPellBinetCoeff_lt_one_of_ne`,
  `not_isIntegral_int_kPellBinetCoeff`, `sum_prime_exponents_lt_mul_sub_one`,
  `sum_prime_exponents_lt`, `prime_exponent_lt`: sharp golden-ratio lower bound on
  $\alpha(k)$, lower exponential bound $\alpha(k)^{n - 2} \le P_n^{(k)}$, unit-bound on
  subdominant Binet coefficients, non-integrality of $f_k(\alpha(k))$ over $\mathbb{Z}$, and
  prime-factorization exponent bounds $\sum_i \beta_i < 1.4(n - 1) < 1.4 n$ and $\beta_i < 1.4 n$.

## Source correspondence

From `main.tex` (`arXiv:2504.19052v1`):
- Section 1.1 (`main.tex` lines 51–77) and Table 1.1 (`\label{tab}`, lines 56–74):
  `maxPrimeFacConv`, `maxPrimeFacConv_def`, `maxPrimeFacConv_zero`,
  `maxPrimeFacConv_one`, `maxPrimeFacConv_neg`, `maxPrimeFacConv_neg_one`,
  `maxPrimeFacConv_natCast`, `maxPrimeFacConv_eq_natAbs_maxPrimeFac`,
  `one_le_maxPrimeFacConv`, `prime_maxPrimeFacConv`, `maxPrimeFacConv_dvd`,
  `le_maxPrimeFacConv`, `isKPellSequence_apply_three`, `kPellStdSeq_three`,
  `isKPellSequence_apply_four`, `kPellStdSeq_four`, `kPell_table_values`,
  `maxPrimeFacConv_kPellStdSeq_mem_of_le_three`, `kPellStdSeq_pos`,
  `twelve_le_kPellStdSeq`, `one_lt_natAbs_kPellStdSeq`.
- Section 2.1, Kiliç's Fibonacci identities (`\label{pnfn}`, `main.tex` lines 110–114):
  `kPellStdSeq_eq_fib`, `kPellStdSeq_add_two_eq_fib_sub_one`.
- Section 2.1, subdominant roots and irreducibility of $\Psi_k(X)$ (`main.tex` lines 115–119):
  `norm_lt_one_of_aeval_kPellCharPoly_eq_zero_of_ne`, `irreducible_kPellCharPoly`,
  `irreducible_map_rat_kPellCharPoly`, `minpoly_rat_kPellRoot`,
  `finrank_adjoin_kPellRoot`.
- Section 2.1, `\eqref{eq2.3m}` and `\eqref{pn_bound}` (`main.tex` lines 119–125):
  `goldenRatio_sq_mul_one_sub_lt_kPellRoot`,
  `isKPellSequence_kPellRoot_zpow_sub_two_le`, `kPellRoot_zpow_sub_two_le_kPellStdSeq`.
- Section 2.1, `\eqref{fk}` and non-integrality of $f_k(\alpha(k))$ (`main.tex` lines 131–140):
  `norm_kPellBinetCoeff_lt_one_of_ne`, `not_isIntegral_int_kPellBinetCoeff`.
- Section 2.1, prime-factorization exponent bounds (`\eqref{pf}` and `\eqref{eq2.7p}`, `main.tex`
  lines 148–173): `sum_prime_exponents_lt_mul_sub_one`, `sum_prime_exponents_lt`,
  `prime_exponent_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_19052

open Int

section MaxPrimeFacConv

/-- The greatest prime divisor $\mathcal{P}(m)$ of an integer $m \in \mathbb{Z}$, with the
convention $\mathcal{P}(0) = \mathcal{P}(\pm 1) = 1$. -/
def maxPrimeFacConv (m : ℤ) : ℕ :=
  if m = 0 then 1 else m.natAbs.maxPrimeFac

/-- Definitional formula unfolding `maxPrimeFacConv`. -/
theorem maxPrimeFacConv_def (m : ℤ) :
    maxPrimeFacConv m = if m = 0 then 1 else m.natAbs.maxPrimeFac :=
  rfl

@[simp, grind =]
theorem maxPrimeFacConv_zero : maxPrimeFacConv 0 = 1 :=
  rfl

@[simp, grind =]
theorem maxPrimeFacConv_one : maxPrimeFacConv 1 = 1 := by
  simp [maxPrimeFacConv]

@[simp, grind =]
theorem maxPrimeFacConv_neg (m : ℤ) : maxPrimeFacConv (-m) = maxPrimeFacConv m := by
  simp [maxPrimeFacConv]

@[grind =]
theorem maxPrimeFacConv_neg_one : maxPrimeFacConv (-1) = 1 := by
  simp

@[simp, grind =]
theorem maxPrimeFacConv_natCast {n : ℕ} (hn : n ≠ 0) :
    maxPrimeFacConv (n : ℤ) = n.maxPrimeFac := by
  simp [maxPrimeFacConv, hn]

/-- For every nonzero integer $m \ne 0$, `maxPrimeFacConv` agrees with `Nat.maxPrimeFac` of
`|m|`. -/
theorem maxPrimeFacConv_eq_natAbs_maxPrimeFac {m : ℤ} (hm : m ≠ 0) :
    maxPrimeFacConv m = m.natAbs.maxPrimeFac := by
  simp [maxPrimeFacConv, hm]

/-- For every integer $m \in \mathbb{Z}$, the largest prime factor under the convention satisfies
$1 \le \mathcal{P}(m)$. -/
theorem one_le_maxPrimeFacConv (m : ℤ) : 1 ≤ maxPrimeFacConv m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [maxPrimeFacConv_eq_natAbs_maxPrimeFac hm, Nat.one_le_maxPrimeFac_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm)

/-- Whenever $|m| > 1$, $\mathcal{P}(m)$ is a prime number. -/
theorem prime_maxPrimeFacConv {m : ℤ} (hm : 1 < m.natAbs) : (maxPrimeFacConv m).Prime := by
  have hne : m ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  rw [maxPrimeFacConv_eq_natAbs_maxPrimeFac hne]
  exact Nat.prime_maxPrimeFac_of_one_lt hm

/-- For every integer $m \in \mathbb{Z}$, $(\mathcal{P}(m) : \mathbb{Z})$ divides $m$. -/
theorem maxPrimeFacConv_dvd {m : ℤ} : (maxPrimeFacConv m : ℤ) ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [maxPrimeFacConv_eq_natAbs_maxPrimeFac hm, Int.natCast_dvd]
    exact Nat.maxPrimeFac_dvd

/-- Every prime divisor $p$ of a nonzero integer $m \ne 0$ satisfies $p \le \mathcal{P}(m)$. -/
theorem le_maxPrimeFacConv {m : ℤ} {p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ m) : p ≤ maxPrimeFacConv m := by
  rw [maxPrimeFacConv_eq_natAbs_maxPrimeFac hm]
  exact Nat.le_maxPrimeFac (Int.natAbs_ne_zero.mpr hm) hp (Int.natCast_dvd.mp hdvd)

end MaxPrimeFacConv

section InitialValuesAndPositivity

open Finset

/-- Every $k$-generalized Pell sequence with $k \ge 2$ satisfies $P_3 = 5$. -/
theorem isKPellSequence_apply_three {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P)
    (hk : 2 ≤ k) : P 3 = 5 := by
  have h := hP.apply_add_one hk (n := 2) le_rfl
  rw [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring, hP.apply_two, hP.apply_one,
    hP.eq_zero_of_nonpos (by omega : 2 - (k : ℤ) ≤ 0)] at h
  linarith

/-- For $k \ge 2$, the third $k$-generalized Pell number equals $5$. -/
@[simp, grind =]
theorem kPellStdSeq_three {k : ℕ} (hk : 2 ≤ k) : kPellStdSeq k 3 = 5 :=
  isKPellSequence_apply_three (isKPellSequence_kPellStdSeq k) hk

/-- Every $k$-generalized Pell sequence with $k \ge 2$ satisfies $P_4 = 12$ when $k = 2$ and
$P_4 = 13$ when $k \ge 3$. -/
theorem isKPellSequence_apply_four {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P)
    (hk : 2 ≤ k) : P 4 = if k = 2 then 12 else 13 := by
  have h := hP.apply_add_one hk (n := 3) (by omega)
  rw [show (3 : ℤ) + 1 = 4 by ring, show (3 : ℤ) - 1 = 2 by ring, isKPellSequence_apply_three hP hk,
    hP.apply_two] at h
  by_cases hk2 : k = 2
  · subst hk2
    rw [show (3 : ℤ) - (2 : ℕ) = 1 by ring, hP.apply_one] at h
    simp [h]
  · rw [hP.eq_zero_of_nonpos (by omega : 3 - (k : ℤ) ≤ 0)] at h
    simp [hk2, h]

/-- For $k \ge 2$, the fourth $k$-generalized Pell number equals $12$ if $k = 2$ and $13$
otherwise. -/
theorem kPellStdSeq_four {k : ℕ} (hk : 2 ≤ k) :
    kPellStdSeq k 4 = if k = 2 then 12 else 13 :=
  isKPellSequence_apply_four (isKPellSequence_kPellStdSeq k) hk

private lemma kPellStdSeq_map_range'_eq {k len : ℕ} {vals : List ℤ}
    (hlen_eq : vals.length = len) (hk : 2 ≤ k) (hlen : 2 ≤ len)
    (h0 : vals[0]?.getD 0 = 1) (h1 : vals[1]?.getD 0 = 2)
    (hstep : ∀ m ∈ Finset.range (len - 2),
      vals[m + 2]?.getD 0 = 3 * vals[m + 1]?.getD 0 - vals[m]?.getD 0 -
        if m + 2 ≤ k then 0 else vals[m + 1 - k]?.getD 0) :
    ((List.range' 1 len).map fun n : ℕ ↦ kPellStdSeq k n) = vals := by
  subst hlen_eq
  have hStd := isKPellSequence_kPellStdSeq k
  have hentry : ∀ idx < vals.length, kPellStdSeq k ((idx + 1 : ℕ) : ℤ) = vals[idx]?.getD 0 := by
    intro idx hlt
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      rcases idx with _ | _ | m
      · simpa using h0.symm
      · simpa [kPellStdSeq_two] using h1.symm
      · have hm1 : kPellStdSeq k ((m + 2 : ℕ) : ℤ) = vals[m + 1]?.getD 0 :=
          ih (m + 1) (by omega) (by omega)
        have hm2 : kPellStdSeq k (((m + 2 : ℕ) : ℤ) - 1) = vals[m]?.getD 0 := by
          simpa only [show ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) - 1 by omega] using
            ih m (by omega) (by omega)
        have hmk : kPellStdSeq k (((m + 2 : ℕ) : ℤ) - (k : ℤ)) =
            if m + 2 ≤ k then 0 else vals[m + 1 - k]?.getD 0 := by
          split_ifs with hle
          · exact kPellStdSeq_of_nonpos k (by omega)
          · simpa only [show ((m + 1 - k + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) - (k : ℤ) by omega]
              using ih (m + 1 - k) (by omega) (by omega)
        have hrec' := hStd.apply_add_one hk (n := ((m + 2 : ℕ) : ℤ)) (by omega)
        have hval := hstep m (Finset.mem_range.mpr (by omega))
        rw [show ((m + 2 : ℕ) : ℤ) + 1 = ((m + 2 + 1 : ℕ) : ℤ) by omega, hm1, hm2, hmk] at hrec'
        exact hrec'.trans hval.symm
  refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
  rw [List.getElem_map, List.getElem_range', show 1 + 1 * idx = idx + 1 by omega, hentry idx hlt2,
    List.getElem?_eq_getElem hlt2, Option.getD_some]

/-- Explicit verification of the first thirteen nonzero $k$-generalized Pell numbers
$P_1^{(k)}, \dots, P_{13}^{(k)}$ for $2 \le k \le 10$. -/
theorem kPell_table_values :
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 2 n) =
      [1, 2, 5, 12, 29, 70, 169, 408, 985, 2378, 5741, 13860, 33461] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 3 n) =
      [1, 2, 5, 13, 33, 84, 214, 545, 1388, 3535, 9003, 22929, 58396] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 4 n) =
      [1, 2, 5, 13, 34, 88, 228, 591, 1532, 3971, 10293, 26680, 69156] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 5 n) =
      [1, 2, 5, 13, 34, 89, 232, 605, 1578, 4116, 10736, 28003, 73041] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 6 n) =
      [1, 2, 5, 13, 34, 89, 233, 609, 1592, 4162, 10881, 28447, 74371] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 7 n) =
      [1, 2, 5, 13, 34, 89, 233, 610, 1596, 4176, 10927, 28592, 74815] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 8 n) =
      [1, 2, 5, 13, 34, 89, 233, 610, 1597, 4180, 10941, 28638, 74960] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 9 n) =
      [1, 2, 5, 13, 34, 89, 233, 610, 1597, 4181, 10945, 28652, 75006] ∧
    ((List.range' 1 13).map fun n : ℕ ↦ kPellStdSeq 10 n) =
      [1, 2, 5, 13, 34, 89, 233, 610, 1597, 4181, 10946, 28656, 75020] := by
  repeat' constructor
  all_goals
    apply kPellStdSeq_map_range'_eq <;> decide

/-- For $k \ge 2$ and $n \le 3$, the largest prime factor $\mathcal{P}(P_n^{(k)})$ belongs to
$\{1, 2, 5\}$. -/
theorem maxPrimeFacConv_kPellStdSeq_mem_of_le_three {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : n ≤ 3) :
    maxPrimeFacConv (kPellStdSeq k n) ∈ ({1, 2, 5} : Finset ℕ) := by
  by_cases hn0 : n ≤ 0
  · rw [kPellStdSeq_of_nonpos k hn0]
    simp
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · rw [kPellStdSeq_two, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
        maxPrimeFacConv_natCast (by decide), Nat.prime_two.maxPrimeFac_eq_self]
      simp
    · rw [kPellStdSeq_three hk, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
        maxPrimeFacConv_natCast (by decide), Nat.prime_five.maxPrimeFac_eq_self]
      simp

private lemma kPellStdSeq_nonneg (k : ℕ) (n : ℤ) : 0 ≤ kPellStdSeq k n := by
  have hStd := isKPellSequence_kPellStdSeq k
  by_cases hn : n ≤ 0
  · rw [kPellStdSeq_of_nonpos k hn]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    clear hn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · simp
      · simp
      · rw [hStd.apply_of_two_le (by omega : 2 ≤ ((m + 2 : ℕ) : ℤ))]
        have h1 : 0 ≤ kPellStdSeq k (((m + 2 : ℕ) : ℤ) - 1) := by
          simpa only [show ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) - 1 by omega] using
            ih (m + 1) (by omega)
        have h2 : 0 ≤ ∑ j ∈ Icc 2 k, kPellStdSeq k (((m + 2 : ℕ) : ℤ) - (j : ℤ)) :=
          sum_nonneg fun j hj ↦ by
            have := (mem_Icc.mp hj).1
            by_cases hle : ((m + 2 : ℕ) : ℤ) - (j : ℤ) ≤ 0
            · rw [kPellStdSeq_of_nonpos k hle]
            · simpa only [show ((m + 2 - j : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) - (j : ℤ) by omega]
                using ih (m + 2 - j) (by omega)
        linarith

private lemma two_mul_kPellStdSeq_le (k : ℕ) {n : ℤ} (hn : 2 ≤ n) :
    2 * kPellStdSeq k (n - 1) ≤ kPellStdSeq k n := by
  rw [(isKPellSequence_kPellStdSeq k).apply_of_two_le hn]
  have hsum : 0 ≤ ∑ j ∈ Icc 2 k, kPellStdSeq k (n - (j : ℤ)) :=
    sum_nonneg fun j _ ↦ kPellStdSeq_nonneg k _
  linarith

/-- For every $k \in \mathbb{N}$ and $n \ge 1$, the $k$-generalized Pell number $P_n^{(k)}$ is
strictly positive. -/
theorem kPellStdSeq_pos {k : ℕ} {n : ℤ} (hn : 1 ≤ n) : 0 < kPellStdSeq k n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := two_mul_kPellStdSeq_le k (n := ((m + 1 : ℕ) : ℤ) + 1) (by omega)
    rw [show ((m + 1 : ℕ) : ℤ) + 1 - 1 = (m : ℤ) + 1 by omega] at hstep
    linarith

private lemma kPellStdSeq_mono_of_one_le (k : ℕ) {m n : ℤ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    kPellStdSeq k m ≤ kPellStdSeq k n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + (d : ℤ) := ⟨(n - m).toNat, by omega⟩
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : 0 < kPellStdSeq k (m + (d : ℤ)) := kPellStdSeq_pos (by omega)
    have hstep := two_mul_kPellStdSeq_le k (n := m + ((d + 1 : ℕ) : ℤ)) (by omega)
    rw [show m + ((d + 1 : ℕ) : ℤ) - 1 = m + (d : ℤ) by omega] at hstep
    linarith

/-- For $k \ge 2$ and $n \ge 4$, the $k$-generalized Pell number satisfies $12 \le P_n^{(k)}$. -/
theorem twelve_le_kPellStdSeq {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 4 ≤ n) :
    12 ≤ kPellStdSeq k n := by
  have h4 : 12 ≤ kPellStdSeq k 4 := by
    rw [kPellStdSeq_four hk]
    split_ifs <;> norm_num
  exact h4.trans (kPellStdSeq_mono_of_one_le k (by omega) hn)

/-- For every $k \in \mathbb{N}$ and $n \ge 2$, the absolute value $|P_n^{(k)}|$ is strictly
greater than $1$. -/
theorem one_lt_natAbs_kPellStdSeq {k : ℕ} {n : ℤ} (hn : 2 ≤ n) :
    1 < (kPellStdSeq k n).natAbs := by
  have h2 : 2 ≤ kPellStdSeq k n := by
    simpa only [kPellStdSeq_two] using kPellStdSeq_mono_of_one_le k (by omega : (1 : ℤ) ≤ 2) hn
  omega

end InitialValuesAndPositivity

section KilicFibonacciIdentities

private lemma fib_two_mul_add_one_eq {m : ℕ} (hm : 2 ≤ m) :
    (Nat.fib (2 * m + 1) : ℤ) = 3 * (Nat.fib (2 * m - 1) : ℤ) - (Nat.fib (2 * m - 3) : ℤ) := by
  set s := 2 * m - 3
  have hs2 : 2 * m - 1 = s + 2 := by omega
  have hs4 : 2 * m + 1 = s + 4 := by omega
  have hf2 : Nat.fib (s + 2) = Nat.fib s + Nat.fib (s + 1) := Nat.fib_add_two
  have hf3 : Nat.fib (s + 3) = Nat.fib (s + 1) + Nat.fib (s + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (s + 4) = Nat.fib (s + 2) + Nat.fib (s + 3) := Nat.fib_add_two
  rw [hs4, hs2]
  omega

/-- Kiliç's identity relating initial $k$-generalized Pell numbers to odd-indexed Fibonacci
numbers: for $1 \le n \le k + 1$, $P_n^{(k)} = F_{2n - 1}$. -/
theorem kPellStdSeq_eq_fib {k n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ k + 1) :
    kPellStdSeq k n = Nat.fib (2 * n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · simp
    · rw [show ((0 + 1 + 1 : ℕ) : ℤ) = 2 from rfl, kPellStdSeq_two]
      rfl
    · have hk : 2 ≤ k := by omega
      have hStd := isKPellSequence_kPellStdSeq k
      have hrec := hStd.apply_add_one hk (n := ((m + 2 : ℕ) : ℤ)) (by omega)
      rw [show ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) by omega,
        show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
        hStd.eq_zero_of_nonpos (by omega : ((m + 2 : ℕ) : ℤ) - (k : ℤ) ≤ 0), sub_zero] at hrec
      rw [hrec, ih (m + 2) (by omega) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega) (by omega),
        show 2 * (m + 3) - 1 = 2 * (m + 2) + 1 by omega,
        fib_two_mul_add_one_eq (m := m + 2) (by omega)]
      congr 2

/-- Kiliç's identity at index $n = k + 2$: for $k \ge 2$, $P_{k+2}^{(k)} = F_{2k + 3} - 1$. -/
theorem kPellStdSeq_add_two_eq_fib_sub_one {k : ℕ} (hk : 2 ≤ k) :
    kPellStdSeq k (k + 2) = (Nat.fib (2 * k + 3) : ℤ) - 1 := by
  have hStd := isKPellSequence_kPellStdSeq k
  have hrec := hStd.apply_add_one hk (n := ((k + 1 : ℕ) : ℤ)) (by omega)
  rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 by omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
    show ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 by omega, kPellStdSeq_one,
    kPellStdSeq_eq_fib (k := k) (n := k + 1) (by omega) le_rfl,
    kPellStdSeq_eq_fib (k := k) (n := k) (by omega) (by omega),
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hrec
  have hfib := fib_two_mul_add_one_eq (m := k + 1) (by omega)
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) - 3 = 2 * k - 1 by omega] at hfib
  linarith

end KilicFibonacciIdentities

section IrreducibilityAndAdjoin

open Polynomial Finset
open scoped IntermediateField

private lemma aeval_kPellCharPoly_div_pow_lt {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    aeval x (kPellCharPoly k) / x ^ k < aeval y (kPellCharPoly k) / y ^ k := by
  have hy : 0 < y := hx.trans hxy
  have hrewrite : ∀ {t : ℝ}, 0 < t →
      aeval t (kPellCharPoly k) / t ^ k =
        1 - 2 * t⁻¹ - ∑ j ∈ range (k - 1), (t ^ (k - j))⁻¹ := by
    intro t ht
    have htne : t ≠ 0 := ht.ne'
    rw [aeval_kPellCharPoly_eq hk, sub_div, sub_div, div_self (pow_ne_zero k htne), sum_div]
    congr 1
    · congr 1
      have htk : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [htk, mul_comm (2 : ℝ), mul_div_mul_left _ _ (pow_ne_zero (k - 1) htne), div_eq_mul_inv]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := by have := mem_range.mp hj; omega
      have hpow : t ^ k = t ^ j * t ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjle]
      rw [hpow, ← div_div, div_self (pow_ne_zero j htne), one_div]
  rw [hrewrite hx, hrewrite hy]
  have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
  have hsum : ∑ j ∈ range (k - 1), (y ^ (k - j))⁻¹ ≤ ∑ j ∈ range (k - 1), (x ^ (k - j))⁻¹ :=
    sum_le_sum fun j _ ↦ inv_anti₀ (pow_pos hx (k - j)) (pow_le_pow_left₀ hx.le hxy.le (k - j))
  linarith

private lemma le_kPellRoot_of_aeval_nonpos {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (heval : aeval x (kPellCharPoly k) ≤ 0) : x ≤ kPellRoot k := by
  by_contra! hlt
  have hmono := aeval_kPellCharPoly_div_pow_lt (by omega : 1 ≤ k) (kPellRoot_pos hk) hlt
  rw [aeval_kPellRoot hk, zero_div] at hmono
  linarith [div_nonpos_of_nonpos_of_nonneg heval (pow_pos hx k).le]

private lemma lt_kPellRoot_of_aeval_neg {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (heval : aeval x (kPellCharPoly k) < 0) : x < kPellRoot k := by
  have hle := le_kPellRoot_of_aeval_nonpos hk hx heval.le
  refine hle.lt_of_ne ?_
  rintro rfl
  rw [aeval_kPellRoot hk] at heval
  exact lt_irrefl 0 heval

/-- For $k \ge 2$, every complex root $z \in \mathbb{C}$ of $\Psi_k(X)$ distinct from the
dominant real root $\alpha(k)$ lies strictly inside the unit circle: $\|z\| < 1$. -/
theorem norm_lt_one_of_aeval_kPellCharPoly_eq_zero_of_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kPellCharPoly k) = 0) (hne : z ≠ (kPellRoot k : ℂ)) :
    ‖z‖ < 1 := by
  by_contra! hge
  apply hne
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := by linarith
  have hpow_eq : z ^ k = 2 * z ^ (k - 1) + ∑ j ∈ range (k - 1), z ^ j := by
    have h := hz
    rw [aeval_kPellCharPoly_eq (by omega)] at h
    linear_combination h
  have hr_aeval : aeval r (kPellCharPoly k) ≤ 0 := by
    rw [aeval_kPellCharPoly_eq (by omega)]
    have h1 : r ^ k = ‖2 * z ^ (k - 1) + ∑ j ∈ range (k - 1), z ^ j‖ := by
      rw [← hpow_eq, norm_pow]
    have h2 : ‖2 * z ^ (k - 1) + ∑ j ∈ range (k - 1), z ^ j‖ ≤
        2 * r ^ (k - 1) + ∑ j ∈ range (k - 1), r ^ j := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simp [norm_pow, r]
      · exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ norm_pow z j)
    linarith
  have hr_le : r ≤ kPellRoot k := le_kPellRoot_of_aeval_nonpos hk hr_pos hr_aeval
  set a : ℝ := Real.goldenRatio ^ 2
  set b : ℝ := 3 - a
  have ha_quad : a ^ 2 - 3 * a + 1 = 0 := Real.goldenRatio_quad_eq_zero
  have hab_mul : a * b = 1 := by dsimp [b]; linear_combination -ha_quad
  have hα_lt_a : kPellRoot k < a := kPellRoot_lt_goldenRatio_sq hk
  have ha_gt_two : 2 < a := (two_lt_kPellRoot hk).trans hα_lt_a
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by nlinarith
  have hb_lt_one : b < 1 := by dsimp [b]; linarith
  have hr_lt_a : r < a := hr_le.trans_lt hα_lt_a
  have hfacC : z ^ 2 - 3 * z + 1 = (z - (a : ℂ)) * (z - (b : ℂ)) := by
    have habC : ((a : ℂ) + (b : ℂ)) = 3 := by dsimp [b]; push_cast; ring
    have hmulC : (a : ℂ) * (b : ℂ) = 1 := by exact_mod_cast hab_mul
    linear_combination z * habC - hmulC
  have hprod_norm : r ^ (k - 1) * (‖z - (a : ℂ)‖ * ‖z - (b : ℂ)‖) = 1 := by
    have h := congr_arg norm (pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk hz)
    rwa [hfacC, norm_mul, norm_mul, norm_pow, norm_neg, norm_one] at h
  have hza : a - r ≤ ‖z - (a : ℂ)‖ := by
    rw [norm_sub_rev]
    simpa [Complex.norm_real, Real.norm_of_nonneg ha_pos.le, r] using
      norm_sub_norm_le (a : ℂ) z
  have hzb : r - b ≤ ‖z - (b : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hb_pos.le, r] using
      norm_sub_norm_le z (b : ℂ)
  have hreal_lb : 1 ≤ r ^ (k - 1) * ((a - r) * (r - b)) := by
    have hfacR : (a - r) * (r - b) = -(r ^ 2 - 3 * r + 1) := by
      have habR : a + b = 3 := by dsimp [b]; ring
      linear_combination r * habR - hab_mul
    have hsub := sub_one_mul_aeval_kPellCharPoly_factored hk r
    have hnonpos : (r - 1) * aeval r (kPellCharPoly k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hr_aeval
    rw [hfacR]
    linarith
  have hzb_le : ‖z - (b : ℂ)‖ ≤ r - b := by
    have h1 : r ^ (k - 1) * ((a - r) * ‖z - (b : ℂ)‖) ≤
        r ^ (k - 1) * (‖z - (a : ℂ)‖ * ‖z - (b : ℂ)‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hza (norm_nonneg _)) (by positivity)
    rw [hprod_norm] at h1
    have h2 := h1.trans hreal_lb
    have hpos_fac : 0 < r ^ (k - 1) * (a - r) := mul_pos (pow_pos hr_pos _) (by linarith)
    nlinarith
  have hsq_eq : (z.re - b) ^ 2 + z.im ^ 2 = (r - b) ^ 2 := by
    have hzb_eq : ‖z - (b : ℂ)‖ = r - b := le_antisymm hzb_le hzb
    have hnsq := Complex.sq_norm (z - (b : ℂ))
    rw [hzb_eq, Complex.normSq_apply] at hnsq
    simpa [← sq] using hnsq.symm
  have hr_sq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    simpa [Complex.normSq_apply, ← sq, r] using (Complex.sq_norm z).symm
  have hre_eq : z.re = r := by nlinarith
  have him_eq : z.im = 0 := by nlinarith
  have hz_eq_r : z = (r : ℂ) := Complex.ext hre_eq him_eq
  have hr_root : aeval r (kPellCharPoly k) = 0 := by
    have hcast : ((aeval r (kPellCharPoly k) : ℝ) : ℂ) = aeval z (kPellCharPoly k) := by
      rw [hz_eq_r, aeval_kPellCharPoly_eq (by omega), aeval_kPellCharPoly_eq (by omega)]
      push_cast
      rfl
    rw [hz] at hcast
    exact Complex.ofReal_eq_zero.mp hcast
  rw [hz_eq_r, kPellRoot_unique hk hr_pos hr_root]

private lemma coeff_zero_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (kPellCharPoly k).coeff 0 = -1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change aeval (0 : ℤ) (kPellCharPoly k) = -1
  rw [aeval_kPellCharPoly_eq (by omega), zero_pow (by omega), zero_pow (by omega), mul_zero,
    sub_zero, zero_sub, neg_inj,
    Finset.sum_eq_single 0 (fun j _ hj ↦ zero_pow hj)
      (fun h0 ↦ absurd (mem_range.mpr (by omega)) h0),
    pow_zero]

/-- For $k \ge 2$, the $k$-Pell characteristic polynomial $\Psi_k(X)$ is irreducible in
$\mathbb{Z}[X]$. -/
theorem irreducible_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) : Irreducible (kPellCharPoly k) := by
  classical
  have hmonic : (kPellCharPoly k).Monic := monic_kPellCharPoly k
  have hzero : (kPellCharPoly k).coeff 0 ≠ 0 := by
    rw [coeff_zero_kPellCharPoly hk]
    norm_num
  refine hmonic.irreducible_of_card_outer_roots_eq_one hzero ?_
  set F := (kPellCharPoly k).map (Int.castRingHom ℂ)
  have hF_monic : F.Monic := hmonic.map _
  have hnodup : F.roots.Nodup := nodup_roots_map_complex_kPellCharPoly hk
  suffices hfilter : (F.roots.filter fun z ↦ 1 ≤ ‖z‖) = {(kPellRoot k : ℂ)} by
    rw [hfilter, Multiset.card_singleton]
  refine (Multiset.Nodup.ext (hnodup.filter _) (Multiset.nodup_singleton _)).mpr fun z ↦ ?_
  rw [Multiset.mem_filter, Multiset.mem_singleton]
  constructor
  · rintro ⟨hz_mem, hznorm⟩
    have hz_eval : aeval z (kPellCharPoly k) = 0 := by
      rwa [Polynomial.mem_roots hF_monic.ne_zero, Polynomial.IsRoot.def,
        show F = (kPellCharPoly k).map (algebraMap ℤ ℂ) from rfl,
        Polynomial.eval_map_algebraMap] at hz_mem
    by_contra hne
    exact (norm_lt_one_of_aeval_kPellCharPoly_eq_zero_of_ne hk hz_eval hne).not_ge hznorm
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mem_roots hF_monic.ne_zero, Polynomial.IsRoot.def,
        show F = (kPellCharPoly k).map (algebraMap ℤ ℂ) from rfl,
        Polynomial.eval_map_algebraMap]
      have hcast : aeval (kPellRoot k : ℂ) (kPellCharPoly k) =
          ((aeval (kPellRoot k) (kPellCharPoly k) : ℝ) : ℂ) := by
        rw [aeval_kPellCharPoly_eq (by omega), aeval_kPellCharPoly_eq (by omega)]
        push_cast
        rfl
      rw [hcast, aeval_kPellRoot hk, Complex.ofReal_zero]
    · rw [Complex.norm_real, Real.norm_of_nonneg (kPellRoot_pos hk).le]
      exact (one_lt_kPellRoot hk).le

/-- For $k \ge 2$, the mapped characteristic polynomial $\Psi_k(X)$ is irreducible in
$\mathbb{Q}[X]$. -/
theorem irreducible_map_rat_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    Irreducible ((kPellCharPoly k).map (algebraMap ℤ ℚ)) :=
  (monic_kPellCharPoly k).irreducible_iff_irreducible_map_fraction_map.mp
    (irreducible_kPellCharPoly hk)

/-- For $k \ge 2$, the minimal polynomial of $\alpha(k)$ over $\mathbb{Q}$ is the mapped
characteristic polynomial $\Psi_k(X) \in \mathbb{Q}[X]$. -/
theorem minpoly_rat_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (kPellRoot k) = (kPellCharPoly k).map (algebraMap ℤ ℚ) := by
  symm
  refine minpoly.eq_of_irreducible_of_monic (irreducible_map_rat_kPellCharPoly hk) ?_
    ((monic_kPellCharPoly k).map (algebraMap ℤ ℚ))
  rw [Polynomial.aeval_map_algebraMap, aeval_kPellRoot hk]

/-- For $k \ge 2$, the simple algebraic extension $\mathbb{Q}(\alpha(k))$ over $\mathbb{Q}$ has
degree $k$. -/
theorem finrank_adjoin_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℚ ℚ⟮kPellRoot k⟯ = k := by
  have hint : IsIntegral ℚ (kPellRoot k) :=
    ⟨(kPellCharPoly k).map (algebraMap ℤ ℚ), (monic_kPellCharPoly k).map _,
      by rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap, aeval_kPellRoot hk]⟩
  rw [IntermediateField.adjoin.finrank hint, minpoly_rat_kPellRoot hk,
    (monic_kPellCharPoly k).natDegree_map, natDegree_kPellCharPoly]

end IrreducibilityAndAdjoin

section GrowthAndBinetProperties

open Polynomial Finset Real
open scoped IntermediateField

private lemma k_add_one_le_goldenRatio_pow {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ) + 1 ≤ goldenRatio ^ k := by
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ_gt : (3 / 2 : ℝ) < goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 4 := ⟨k - 4, by omega⟩
  clear hk
  induction m with
  | zero =>
    have h4 : goldenRatio ^ 4 = 3 * goldenRatio + 2 := by
      calc
        goldenRatio ^ 4 = (goldenRatio ^ 2) ^ 2 := by ring
        _ = (goldenRatio + 1) ^ 2 := by rw [Real.goldenRatio_sq]
        _ = goldenRatio ^ 2 + 2 * goldenRatio + 1 := by ring
        _ = 3 * goldenRatio + 2 := by rw [Real.goldenRatio_sq]; ring
    rw [Nat.zero_add, h4]
    push_cast
    linarith
  | succ m ih =>
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]
    push_cast at ih ⊢
    nlinarith

/-- For $k \ge 2$, the dominant root $\alpha(k)$ satisfies the lower bound
$\varphi^2 (1 - \varphi^{-k}) < \alpha(k)$. -/
theorem goldenRatio_sq_mul_one_sub_lt_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    goldenRatio ^ 2 * (1 - goldenRatio ^ (-(k : ℤ))) < kPellRoot k := by
  have hφ_pos : 0 < goldenRatio := Real.goldenRatio_pos
  have hφ_ne : goldenRatio ≠ 0 := hφ_pos.ne'
  have hφ_gt1 : 1 < goldenRatio := Real.one_lt_goldenRatio
  by_cases hk3 : k ≤ 3
  · have hpow_ge : goldenRatio ^ (-3 : ℤ) ≤ goldenRatio ^ (-(k : ℤ)) :=
      zpow_le_zpow_right₀ hφ_gt1.le (by omega)
    have h3_eq : goldenRatio ^ 2 * (1 - goldenRatio ^ (-3 : ℤ)) = 2 := by
      apply mul_right_cancel₀ hφ_ne
      have hsq := Real.goldenRatio_sq
      have hc : goldenRatio ^ 2 * (goldenRatio ^ (-3 : ℤ) * goldenRatio) = 1 := by
        rw [← zpow_add_one₀ hφ_ne, show (-3 : ℤ) + 1 = -2 by ring,
          ← zpow_natCast goldenRatio 2, ← zpow_add₀ hφ_ne,
          show ((2 : ℕ) : ℤ) + -2 = 0 by omega, zpow_zero]
      linear_combination (goldenRatio + 1) * hsq - hc
    have hle2 : goldenRatio ^ 2 * (1 - goldenRatio ^ (-(k : ℤ))) ≤ 2 := by
      have h1 : 1 - goldenRatio ^ (-(k : ℤ)) ≤ 1 - goldenRatio ^ (-3 : ℤ) := by linarith
      nlinarith [pow_pos hφ_pos 2]
    exact hle2.trans_lt (two_lt_kPellRoot hk)
  · push Not at hk3
    set x := goldenRatio ^ 2 * (1 - goldenRatio ^ (-(k : ℤ)))
    set δ := goldenRatio ^ (2 - (k : ℤ))
    have hx_eq : x = goldenRatio ^ 2 - δ := by
      dsimp [x, δ]
      have hmul_zpow :
          goldenRatio ^ 2 * goldenRatio ^ (-(k : ℤ)) = goldenRatio ^ (2 - (k : ℤ)) := by
        rw [← zpow_natCast goldenRatio 2, ← zpow_add₀ hφ_ne]
        congr 1
      rw [mul_sub, mul_one, hmul_zpow]
    have hδ_pos : 0 < δ := zpow_pos hφ_pos _
    have hδ_lt_one : δ < 1 := zpow_lt_one_of_neg₀ hφ_gt1 (by omega)
    have hφ2_gt : (5 / 2 : ℝ) < goldenRatio ^ 2 := by
      rw [goldenRatio_sq_eq]
      have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have hx_gt_one : 1 < x := by rw [hx_eq]; linarith
    refine lt_kPellRoot_of_aeval_neg hk (by linarith) ?_
    have hfac := sub_one_mul_aeval_kPellCharPoly_factored hk x
    suffices hprod_gt : 1 < x ^ (k - 1) * (3 * x - x ^ 2 - 1) by
      have hneg : (x - 1) * aeval x (kPellCharPoly k) < 0 := by linarith
      nlinarith
    have hquad_x : 3 * x - x ^ 2 - 1 = δ * ((2 * goldenRatio ^ 2 - 3) - δ) := by
      rw [hx_eq]
      linear_combination -Real.goldenRatio_quad_eq_zero
    have hpow_δ : x ^ (k - 1) * δ =
        goldenRatio ^ k * (1 - goldenRatio ^ (-(k : ℤ))) ^ (k - 1) := by
      dsimp [x, δ]
      rw [mul_pow, mul_right_comm, ← pow_mul, ← zpow_natCast goldenRatio (2 * (k - 1)),
        ← zpow_add₀ hφ_ne, show ((2 * (k - 1) : ℕ) : ℤ) + (2 - (k : ℤ)) = (k : ℤ) by omega,
        zpow_natCast]
    have hbern : 1 + ((k - 1 : ℕ) : ℝ) * (-goldenRatio ^ (-(k : ℤ))) ≤
        (1 + (-goldenRatio ^ (-(k : ℤ)))) ^ (k - 1) :=
      one_add_mul_le_pow
        (by linarith [zpow_le_one_of_nonpos₀ hφ_gt1.le (by omega : -(k : ℤ) ≤ 0)]) (k - 1)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hbern
    have hmul_bern := mul_le_mul_of_nonneg_left hbern (pow_pos hφ_pos k).le
    have hcancel_k : goldenRatio ^ k * goldenRatio ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_natCast goldenRatio k, ← zpow_add₀ hφ_ne, add_neg_cancel, zpow_zero]
    have hφk_lb : 2 ≤ goldenRatio ^ k - ((k - 1 : ℕ) : ℝ) := by
      have hgk := k_add_one_le_goldenRatio_pow (by omega : 4 ≤ k)
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hfirst_ge_two : 2 ≤ x ^ (k - 1) * δ := by
      rw [hpow_δ]
      calc
        (2 : ℝ) ≤ goldenRatio ^ k - ((k - 1 : ℕ) : ℝ) := hφk_lb
        _ = goldenRatio ^ k * (1 - ((k - 1 : ℕ) : ℝ) * goldenRatio ^ (-(k : ℤ))) := by
          rw [mul_sub, mul_one, mul_left_comm, hcancel_k, mul_one]
        _ ≤ goldenRatio ^ k * (1 - goldenRatio ^ (-(k : ℤ))) ^ (k - 1) := hmul_bern
    have hsecond_gt_one : 1 < (2 * goldenRatio ^ 2 - 3) - δ := by linarith
    rw [hquad_x, ← mul_assoc]
    nlinarith

/-- Lower exponential bound for $k$-generalized Pell sequences: for $k \ge 2$, any
$k$-generalized Pell sequence $P : \mathbb{Z} \to \mathbb{Z}$, and every $n \ge 1$,
$\alpha(k)^{n - 2} \le P_n$. -/
theorem isKPellSequence_kPellRoot_zpow_sub_two_le {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) :
    kPellRoot k ^ (n - 2) ≤ (P n : ℝ) := by
  rw [hP.eq_kPellStdSeq]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
  have hm1 : 1 ≤ m := by omega
  clear hn hP
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmk : m ≤ k + 1
    · rcases eq_or_lt_of_le hm1 with rfl | hm2
      · rw [Nat.cast_one, kPellStdSeq_one, Int.cast_one, show (1 : ℤ) - 2 = -1 by ring]
        exact zpow_le_one_of_nonpos₀ (one_lt_kPellRoot hk).le (by omega)
      · rw [kPellStdSeq_eq_fib hm1 hmk, Int.cast_natCast,
          show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega, zpow_natCast]
        have h1 : kPellRoot k ^ (m - 2) ≤ (goldenRatio ^ 2) ^ (m - 2) :=
          pow_le_pow_left₀ (kPellRoot_pos hk).le (kPellRoot_lt_goldenRatio_sq hk).le _
        have h2 : (goldenRatio ^ 2) ^ (m - 2) ≤ goldenRatio ^ ((2 * m - 1) - 2) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
        have hfib : ∀ t : ℕ, 2 ≤ t → goldenRatio ^ (t - 2) ≤ (Nat.fib t : ℝ) := by
          intro t ht
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            rcases t with _ | _ | _ | t'
            · omega
            · omega
            · simp
            · rcases t' with _ | t''
              · have hsqrt5 : Real.sqrt 5 < 3 := by
                  rw [Real.sqrt_lt' (by norm_num)]; norm_num
                simp only [Real.goldenRatio]
                have hF3 : (Nat.fib 3 : ℝ) = 2 := by norm_num
                linarith
              · have hrec : goldenRatio ^ (t'' + 4 - 2) =
                    goldenRatio ^ (t'' + 3 - 2) + goldenRatio ^ (t'' + 2 - 2) := by
                  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := Real.goldenRatio_sq
                  calc goldenRatio ^ (t'' + 4 - 2)
                      = goldenRatio ^ t'' * goldenRatio ^ 2 := by
                        rw [← pow_add]; rfl
                    _ = goldenRatio ^ t'' * (goldenRatio + 1) := by rw [hsq]
                    _ = goldenRatio ^ (t'' + 3 - 2) + goldenRatio ^ (t'' + 2 - 2) := by
                        rw [show t'' + 3 - 2 = t'' + 1 by omega,
                          show t'' + 2 - 2 = t'' by omega, pow_succ]; ring
                have hF : (Nat.fib (t'' + 4) : ℝ) =
                    (Nat.fib (t'' + 3) : ℝ) + (Nat.fib (t'' + 2) : ℝ) := by
                  rw [show t'' + 4 = (t'' + 2) + 2 by omega, Nat.fib_add_two]
                  push_cast; ring
                linarith [ih (t'' + 3) (by omega) (by omega),
                  ih (t'' + 2) (by omega) (by omega)]
        exact (h1.trans h2).trans (hfib (2 * m - 1) (by omega))
    · push Not at hmk
      have hStd := isKPellSequence_kPellStdSeq k
      rw [hStd.apply_of_two_le (by omega : 2 ≤ (m : ℤ)), Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_sum, kPellRoot_zpow_eq_two_mul_add_sum hk ((m : ℤ) - 2)]
      have hprev : kPellRoot k ^ ((m : ℤ) - 2 - 1) ≤ (kPellStdSeq k ((m : ℤ) - 1) : ℝ) := by
        simpa only [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
          show (m : ℤ) - 1 - 2 = (m : ℤ) - 2 - 1 by ring] using
          ih (m - 1) (by omega) (by omega)
      have hsum : (∑ j ∈ Icc 2 k, kPellRoot k ^ ((m : ℤ) - 2 - (j : ℤ))) ≤
          ∑ j ∈ Icc 2 k, (kPellStdSeq k ((m : ℤ) - (j : ℤ)) : ℝ) :=
        sum_le_sum fun j hj ↦ by
          have := mem_Icc.mp hj
          simpa only [show ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by omega,
            show (m : ℤ) - (j : ℤ) - 2 = (m : ℤ) - 2 - (j : ℤ) by ring] using
            ih (m - j) (by omega) (by omega)
      linarith

/-- Lower exponential bound for the canonical $k$-generalized Pell sequence: for $k \ge 2$ and
$n \ge 1$, $\alpha(k)^{n - 2} \le P_n^{(k)}$. -/
theorem kPellRoot_zpow_sub_two_le_kPellStdSeq {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) :
    kPellRoot k ^ (n - 2) ≤ (kPellStdSeq k n : ℝ) :=
  isKPellSequence_kPellRoot_zpow_sub_two_le (isKPellSequence_kPellStdSeq k) hk hn

/-- For $k \ge 2$ and every complex root $z \in \mathbb{C}$ of $\Psi_k(X)$ distinct from
$\alpha(k)$, the Binet coefficient satisfies $\|f_k(z)\| < 1$. -/
theorem norm_kPellBinetCoeff_lt_one_of_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kPellCharPoly k) = 0) (hne : z ≠ (kPellRoot k : ℂ)) :
    ‖kPellBinetCoeff k z‖ < 1 := by
  have hr : ‖z‖ < 1 := norm_lt_one_of_aeval_kPellCharPoly_eq_zero_of_ne hk hz hne
  have hzne : z ≠ 0 := ne_zero_of_aeval_kPellCharPoly_eq_zero hk hz
  by_cases hk2 : k = 2
  · subst hk2
    have hz2 : z ^ 2 - 2 * z - 1 = 0 := by
      simpa [aeval_kPellCharPoly_eq (by omega : 1 ≤ 2)] using hz
    have hden : (((2 : ℕ) : ℂ) + 1) * z ^ 2 - 3 * ((2 : ℕ) : ℂ) * z + (((2 : ℕ) : ℂ) - 1) = 4 := by
      push_cast
      linear_combination 3 * hz2
    rw [kPellBinetCoeff_def, hden, norm_div, Complex.norm_ofNat]
    have hnum : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
    linarith
  · by_cases hk3 : k = 3
    · subst hk3
      have hz3 : z ^ 3 - 2 * z ^ 2 - z - 1 = 0 := by
        have h := hz
        rw [aeval_kPellCharPoly_eq (by omega : 1 ≤ 3), Finset.sum_range_succ,
          Finset.sum_range_one, pow_zero, pow_one] at h
        linear_combination h
      set den : ℂ := (((3 : ℕ) : ℂ) + 1) * z ^ 2 - 3 * ((3 : ℕ) : ℂ) * z + (((3 : ℕ) : ℂ) - 1)
      have hbezout : (11 * z ^ 2 - 12 * z - 14) * den = 87 * (z - 1) := by
        dsimp [den]
        linear_combination (44 * z - 59) * hz3
      have hz1_ne : z - 1 ≠ 0 := fun h0 ↦ by
        have : z = 1 := sub_eq_zero.mp h0
        subst this
        simp at hr
      have h87_ne : (87 : ℂ) ≠ 0 := by norm_num
      have hden_ne : den ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hbezout
        exact mul_ne_zero h87_ne hz1_ne hbezout.symm
      have hfk_eq : kPellBinetCoeff 3 z = (11 * z ^ 2 - 12 * z - 14) / 87 := by
        rw [kPellBinetCoeff_def, div_eq_div_iff hden_ne h87_ne]
        linear_combination -hbezout
      rw [hfk_eq, norm_div, Complex.norm_ofNat]
      have htri1 : ‖11 * z ^ 2 - 12 * z - 14‖ ≤ ‖11 * z ^ 2 - 12 * z‖ + ‖(14 : ℂ)‖ :=
        norm_sub_le _ _
      have htri2 : ‖11 * z ^ 2 - 12 * z‖ ≤ ‖11 * z ^ 2‖ + ‖12 * z‖ := norm_sub_le _ _
      simp only [norm_mul, norm_pow, Complex.norm_ofNat] at htri1 htri2
      have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      linarith
    · have hk4 : 4 ≤ k := by omega
      have hprod := pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk hz
      have hpow_ne : z ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hzne
      have hpara : ‖z + 1‖ ^ 2 + ‖z - 1‖ ^ 2 = 2 * (‖z‖ ^ 2 + 1) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          Complex.sub_re, Complex.sub_im, add_zero, sub_zero]
        ring
      have hpara_lt : ‖z + 1‖ ^ 2 + ‖z - 1‖ ^ 2 < 4 := by
        nlinarith [norm_nonneg z]
      have hu_lt : ‖z - 1‖ < 2 := by nlinarith [norm_nonneg (z + 1), norm_nonneg (z - 1)]
      have huv_lt : ‖z ^ 2 - 1‖ < 2 := by
        have hfac2 : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
        rw [hfac2, norm_mul]
        nlinarith [sq_nonneg (‖z + 1‖ - ‖z - 1‖)]
      have hpow_le : ‖z‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hr.le
      have hsum_lt : ‖z ^ (k - 1) * (z - 1)‖ + ‖(z ^ 2 - 1) * z ^ (k - 1)‖ < (k : ℝ) := by
        rw [norm_mul, norm_mul, norm_pow]
        have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith [norm_nonneg (z - 1), norm_nonneg (z ^ 2 - 1), pow_nonneg (norm_nonneg z) (k - 1)]
      have hden_lb : (k : ℝ) - ‖(z ^ 2 - 1) * z ^ (k - 1)‖ ≤
          ‖(z ^ 2 - 1) * z ^ (k - 1) - (k : ℂ)‖ := by
        have htri := norm_sub_norm_le (k : ℂ) ((z ^ 2 - 1) * z ^ (k - 1))
        rw [Complex.norm_natCast, norm_sub_rev] at htri
        linarith
      have hden_pos : 0 < ‖(z ^ 2 - 1) * z ^ (k - 1) - (k : ℂ)‖ := by
        linarith [norm_nonneg (z ^ (k - 1) * (z - 1))]
      have hfk_alt : kPellBinetCoeff k z =
          (z ^ (k - 1) * (z - 1)) / ((z ^ 2 - 1) * z ^ (k - 1) - (k : ℂ)) := by
        rw [kPellBinetCoeff_eq_alt]
        have hmul_den : ((k : ℂ) * (z ^ 2 - 3 * z + 1) + z ^ 2 - 1) * z ^ (k - 1) =
            (z ^ 2 - 1) * z ^ (k - 1) - (k : ℂ) := by
          calc
            ((k : ℂ) * (z ^ 2 - 3 * z + 1) + z ^ 2 - 1) * z ^ (k - 1)
              = (k : ℂ) * (z ^ (k - 1) * (z ^ 2 - 3 * z + 1)) + (z ^ 2 - 1) * z ^ (k - 1) := by
                ring
            _ = (z ^ 2 - 1) * z ^ (k - 1) - (k : ℂ) := by rw [hprod]; ring
        rw [← mul_div_mul_right (z - 1) _ hpow_ne, hmul_den, mul_comm (z - 1)]
      rw [hfk_alt, norm_div, div_lt_one hden_pos]
      linarith

/-- For $k \ge 2$, the dominant Binet coefficient $f_k(\alpha(k))$ is not an algebraic integer over
$\mathbb{Z}$. -/
theorem not_isIntegral_int_kPellBinetCoeff {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsIntegral ℤ (kPellBinetCoeff k (kPellRoot k)) := by
  classical
  intro hint
  set α := kPellRoot k
  have hα_intQ : IsIntegral ℚ α :=
    ⟨(kPellCharPoly k).map (algebraMap ℤ ℚ), (monic_kPellCharPoly k).map _,
      by rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap, aeval_kPellRoot hk]⟩
  have hfin : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_intQ
  let α₀ : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  let y : ℚ⟮α⟯ := kPellBinetCoeff k α₀
  have hy_coe : (algebraMap ℚ⟮α⟯ ℝ) y = kPellBinetCoeff k α := by
    change (y : ℝ) = kPellBinetCoeff k α
    dsimp [y, α₀]; rw [kPellBinetCoeff_def, kPellBinetCoeff_def]; rfl
  have hy_int : IsIntegral ℤ y := by
    rwa [← isIntegral_algebraMap_iff (B := ℝ), hy_coe]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hpos := kPellBinetCoeff_kPellRoot_pos hk
    rw [← hy_coe, hy0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ y) := Algebra.isIntegral_norm ℚ hy_int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy_ne
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hnorm_ne
    rw [← hm, hm0, map_zero]
  have hnorm_ge_one : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ := by
    rw [← hm, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, eq_intCast,
      Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm_ne
  have hprod_emb := Algebra.norm_eq_prod_embeddings ℚ ℂ y
  let σ₀ : ℚ⟮α⟯ →ₐ[ℚ] ℂ :=
    ((Algebra.ofId ℝ ℂ).restrictScalars ℚ).comp (IntermediateField.val ℚ⟮α⟯)
  have hσ_y : ∀ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, σ y = kPellBinetCoeff k (σ α₀) := by
    intro σ
    dsimp [y]; rw [kPellBinetCoeff_def, kPellBinetCoeff_def]
    simp [map_div₀, map_ofNat]
  have hσ_root : ∀ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, aeval (σ α₀) (kPellCharPoly k) = 0 := by
    intro σ
    have hα₀_eval : α₀ ^ k - 2 * α₀ ^ (k - 1) - ∑ j ∈ range (k - 1), α₀ ^ j = 0 := by
      apply (algebraMap ℚ⟮α⟯ ℝ).injective
      have h := aeval_kPellRoot hk
      rw [aeval_kPellCharPoly_eq (by omega)] at h
      change ((α₀ ^ k - 2 * α₀ ^ (k - 1) - ∑ j ∈ range (k - 1), α₀ ^ j : ℚ⟮α⟯) : ℝ) = 0
      push_cast
      exact h
    have hmap := congr_arg σ hα₀_eval
    rw [aeval_kPellCharPoly_eq (by omega)]
    simpa [map_sum, map_ofNat] using hmap
  have hσ_ne : ∀ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, σ ≠ σ₀ → σ α₀ ≠ (α : ℂ) := by
    intro σ hne_σ h_eq
    apply hne_σ
    apply (IntermediateField.adjoin.powerBasis hα_intQ).algHom_ext
    rw [IntermediateField.adjoin.powerBasis_gen]
    exact h_eq
  have hσ₀_norm : ‖σ₀ y‖ < 1 / 2 := by
    rw [show σ₀ y = ((kPellBinetCoeff k α : ℝ) : ℂ) from congr_arg Complex.ofReal hy_coe,
      Complex.norm_real, Real.norm_of_nonneg (kPellBinetCoeff_kPellRoot_pos hk).le]
    exact kPellBinetCoeff_kPellRoot_lt hk
  have hrest_le : ‖∏ σ ∈ Finset.univ.erase σ₀, σ y‖ ≤ 1 := by
    have hnn : ‖∏ σ ∈ Finset.univ.erase σ₀, σ y‖₊ ≤ 1 := by
      rw [nnNorm_prod]
      exact Finset.prod_le_one fun σ hσ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, hσ_y σ]
        exact (norm_kPellBinetCoeff_lt_one_of_ne hk (hσ_root σ)
          (hσ_ne σ (Finset.mem_erase.mp hσ).1)).le
    exact_mod_cast hnn
  have hprod_lt_half : ‖∏ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, σ y‖ < 1 / 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀), norm_mul]
    nlinarith [norm_nonneg (σ₀ y), norm_nonneg (∏ σ ∈ Finset.univ.erase σ₀, σ y)]
  rw [hprod_emb] at hnorm_ge_one
  linarith

private lemma two_mul_log_goldenRatio_lt_log_two :
    2 * Real.log goldenRatio < 1.4 * Real.log 2 := by
  have hφ_pos : 0 < goldenRatio := Real.goldenRatio_pos
  have hφ_lt : goldenRatio < 1.62 := by
    rw [Real.goldenRatio]
    have hsqrt5 : Real.sqrt 5 < 2.24 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2.24)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  have hpow10 : goldenRatio ^ 10 < (2 : ℝ) ^ 7 :=
    (pow_lt_pow_left₀ hφ_lt hφ_pos.le (by norm_num)).trans (by norm_num)
  have hlog := Real.log_lt_log (pow_pos hφ_pos 10) hpow10
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- For $k \ge 2$, $n \ge 4$, and any factorization $\prod_{i=1}^s p_i^{\beta_i} = P_n^{(k)}$ with
$p_i \ge 2$ for all $i$, the sum of exponents satisfies $\sum_{i=1}^s \beta_i < 1.4(n - 1)$. -/
theorem sum_prime_exponents_lt_mul_sub_one {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    {p β : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hprod : (∏ i, p i ^ β i : ℤ) = kPellStdSeq k n) :
    (∑ i, β i : ℝ) < 1.4 * ((n : ℝ) - 1) := by
  have htwo_pow : (2 : ℝ) ^ (∑ i : Fin s, β i) ≤ (kPellStdSeq k n : ℝ) := by
    have hnat : 2 ^ (∑ i : Fin s, β i) ≤ ∏ i : Fin s, p i ^ β i := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_left (hp i) (β i)
    have hcast1 : ((2 ^ (∑ i : Fin s, β i) : ℕ) : ℝ) ≤ ((∏ i : Fin s, p i ^ β i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hcast2 : ((∏ i : Fin s, p i ^ β i : ℕ) : ℝ) = (kPellStdSeq k n : ℝ) := by
      rw [← hprod]; push_cast; rfl
    simpa [hcast2] using hcast1
  have hP_le : (kPellStdSeq k n : ℝ) ≤ kPellRoot k ^ (n - 1) := by
    simpa only [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast] using
      (isKPellSequence_kPellStdSeq k).le_kPellRoot_zpow_sub_one hk (n : ℤ)
  have hroot_lt : kPellRoot k ^ (n - 1) < goldenRatio ^ (2 * (n - 1)) := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (kPellRoot_lt_goldenRatio_sq hk) (kPellRoot_pos hk).le (by omega)
  have hlog := Real.log_lt_log (by positivity) ((htwo_pow.trans hP_le).trans_lt hroot_lt)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hφ_bound := mul_lt_mul_of_pos_left two_mul_log_goldenRatio_lt_log_two hn1_pos
  nlinarith

/-- For $k \ge 2$, $n \ge 4$, and any factorization $\prod_{i=1}^s p_i^{\beta_i} = P_n^{(k)}$ with
$p_i \ge 2$ for all $i$, the sum of exponents satisfies $\sum_{i=1}^s \beta_i < 1.4 n$. -/
theorem sum_prime_exponents_lt {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    {p β : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hprod : (∏ i, p i ^ β i : ℤ) = kPellStdSeq k n) :
    (∑ i, β i : ℝ) < 1.4 * (n : ℝ) := by
  linarith [sum_prime_exponents_lt_mul_sub_one hk hn hp hprod]

/-- For $k \ge 2$, $n \ge 4$, and any factorization $\prod_{i=1}^s p_i^{\beta_i} = P_n^{(k)}$ with
$p_i \ge 2$ for all $i$, each exponent satisfies $\beta_i < 1.4 n$. -/
theorem prime_exponent_lt {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    {p β : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hprod : (∏ i, p i ^ β i : ℤ) = kPellStdSeq k n) (i : Fin s) :
    (β i : ℝ) < 1.4 * (n : ℝ) := by
  have hle : (β i : ℝ) ≤ ∑ j : Fin s, (β j : ℝ) :=
    Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (β j)) (Finset.mem_univ i)
  exact hle.trans_lt (sum_prime_exponents_lt hk hn hp hprod)

end GrowthAndBinetProperties

end Papers.arxiv_2504_19052
