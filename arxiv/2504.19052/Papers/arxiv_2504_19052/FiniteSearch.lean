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

public import PaperLib.Data.Int.KPell

import Papers.arxiv_2504_19052.SmoothFibonacci

/-!
# Kernel-Verified Small-Index Smoothness Search for $k$-Generalized Pell Numbers

Kernel-verified (`decide`) classification of all $\{2, 3, 5, 7\}$-smooth $k$-generalized Pell
numbers $P_n^{(k)}$ for $2 \le k \le 60$ and $4 \le n \le 60$, supporting Theorem 1.2 of Herbert
Batte, *"On the Largest Prime factor of the $k$-generalized Pell numbers"* (`arXiv:2504.19052v1`)
under standard Lean axioms.

## Main declarations

- `kPellNatList`, `kPellNatList_eq_map_range`: pure-`Nat` iterative evaluator matching
  `kPellStdSeq`.
- `stripPrime`, `isSevenSmoothNat`, `isSevenSmoothNat_iff_of_lt`: pure-`Nat`
  $\{2, 3, 5, 7\}$-smoothness checker (exact for $m < 2^{120}$).
- `checkKPellRow`, `checkSmallKPellRange`, `checkSmallKPellRange_sixty`: kernel-verified range
  checker ($2 \le k \le 60$, $k + 2 \le n \le 60$).
- `kPellStdSeq_two_four`, `kPellStdSeq_two_six`, `kPellStdSeq_three_six`, `kPellStdSeq_five_ten`,
  `kPellStdSeq_eq_sevenSmooth_of_le_sixty`, `kPellStdSeq_eq_sevenSmooth_iff_of_le_sixty`:
  witness values and complete small-index classification (`main.tex` `\label{1.2p}`, line 693).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int

/-- Total index lookup in a `List ℕ` returning `0` when out of bounds. -/
@[expose] def listAtZero : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listAtZero xs n

private lemma listAtZero_eq_getElem?_getD (l : List ℕ) (i : ℕ) :
    listAtZero l i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [listAtZero]
  | cons x xs ih => cases i <;> simp [listAtZero, ih]

/-- Compute `[P_n^{(k)}, P_{n-1}^{(k)}, ..., P_0^{(k)}]` over `ℕ` by stepping the shifted
recurrence `P_{m+1} = 3 * P_m - P_{m-1} - P_{m-k}` from `n = 0, 1, 2`. -/
@[expose] def kPellRevList (k : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [2, 1, 0]
  | m + 3 =>
    match kPellRevList k (m + 2) with
    | p :: p1 :: rest =>
      let sub := if k < m + 2 then listAtZero rest (k - 2) else 0
      (3 * p - p1 - sub) :: p :: p1 :: rest
    | acc => acc

/-- Fast pure-`Nat` iterative evaluator returning `[P_0^{(k)}, P_1^{(k)}, ..., P_{maxN}^{(k)}]`. -/
@[expose] def kPellNatList (k maxN : ℕ) : List ℕ := (kPellRevList k maxN).reverse

/-- Definitional formula for `kPellNatList`. -/
theorem kPellNatList_def (k maxN : ℕ) :
    kPellNatList k maxN = (kPellRevList k maxN).reverse := rfl

private lemma kPellStdSeq_nonneg (k : ℕ) (n : ℤ) : 0 ≤ kPellStdSeq k n := by
  by_cases hn : 1 ≤ n
  · exact (kPellStdSeq_pos hn).le
  · rw [kPellStdSeq_of_nonpos k (by omega)]

private lemma range_reverse_succ (n : ℕ) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]

private lemma kPellRevList_eq {k n : ℕ} (hk : 2 ≤ k) :
    kPellRevList k n = (List.range (n + 1)).reverse.map fun m : ℕ ↦ (kPellStdSeq k m).toNat := by
  induction n with
  | zero => simp [kPellRevList]
  | succ n ih =>
    rcases n with _ | _ | m
    · simp [kPellRevList, List.range_succ]
    · simp [kPellRevList, List.range_succ]
    · set r := m + 2
      have hsplit : (List.range (r + 1)).reverse =
          r :: (r - 1) :: (List.range (r - 1)).reverse := by
        rw [range_reverse_succ, show r = (r - 1) + 1 by omega, range_reverse_succ]
        simp [show r - 1 + 1 = r by omega]
      change kPellRevList k (m + 3) =
        (List.range (r + 2)).reverse.map fun j : ℕ ↦ (kPellStdSeq k j).toNat
      rw [kPellRevList, ih, range_reverse_succ (r + 1), hsplit, List.map_cons, List.map_cons,
        List.map_cons, List.map_cons]
      dsimp only; congr 1
      set f : ℕ → ℕ := fun j ↦ (kPellStdSeq k j).toNat
      have hrest : (if k < r then listAtZero ((List.range (r - 1)).reverse.map f) (k - 2) else 0) =
          (kPellStdSeq k ((r : ℤ) - (k : ℤ))).toNat := by
        by_cases hkr : k < r
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkr h, listAtZero_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem
              (by rw [List.length_reverse, List.length_range]; omega),
            List.getElem_reverse, List.getElem_range]
          simp only [List.length_range, Option.map_some, Option.getD_some, f]
          rw [show ((r - 1 - 1 - (k - 2) : ℕ) : ℤ) = (r : ℤ) - (k : ℤ) by omega]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkr]
          simp [kPellStdSeq_of_nonpos k (by omega : (r : ℤ) - (k : ℤ) ≤ 0)]
      have hrec := (isKPellSequence_kPellStdSeq k).apply_add_one hk (n := (r : ℤ)) (by omega)
      have htn (j : ℤ) : ((kPellStdSeq k j).toNat : ℤ) = kPellStdSeq k j :=
        Int.toNat_of_nonneg (kPellStdSeq_nonneg k j)
      have := htn r; have := htn ((r : ℤ) - 1)
      have := htn ((r : ℤ) - (k : ℤ)); have := htn ((r : ℤ) + 1)
      rw [hrest]; dsimp [f]
      rw [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]
      omega

/-- For every `k ≥ 2` and `maxN : ℕ`, `kPellNatList k maxN` equals the list of nonnegative
`k`-generalized Pell numbers `[(kPellStdSeq k 0).toNat, ..., (kPellStdSeq k maxN).toNat]`. -/
theorem kPellNatList_eq_map_range {k : ℕ} (hk : 2 ≤ k) (maxN : ℕ) :
    kPellNatList k maxN = (List.range (maxN + 1)).map fun n : ℕ ↦ (kPellStdSeq k n).toNat := by
  rw [kPellNatList_def, kPellRevList_eq hk, ← List.map_reverse, List.reverse_reverse]

private lemma kPellStdSeq_toNat_lt_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 60) :
    (kPellStdSeq k n).toNat < 2 ^ 120 := by
  have hpow3 : ∀ m : ℕ, kPellStdSeq k m ≤ (3 : ℤ) ^ m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | r
      · simp
      · simp
      · rw [show ((0 + 1 + 1 : ℕ) : ℤ) = 2 from rfl, kPellStdSeq_two]; norm_num
      · have hrec := (isKPellSequence_kPellStdSeq k).apply_add_one hk
          (n := ((r + 2 : ℕ) : ℤ)) (by omega)
        rw [show ((r + 3 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) + 1 by omega, hrec]
        linarith [kPellStdSeq_nonneg k (((r + 2 : ℕ) : ℤ) - 1),
          kPellStdSeq_nonneg k (((r + 2 : ℕ) : ℤ) - k), ih (r + 2) (by omega),
          show 3 * (3 : ℤ) ^ (r + 2) = (3 : ℤ) ^ (r + 3) by rw [← pow_succ']]
  have hnat : (kPellStdSeq k n).toNat ≤ 3 ^ n := Int.toNat_le.mpr (by simpa using hpow3 n)
  exact (hnat.trans (Nat.pow_le_pow_right (by decide) hn)).trans_lt (by norm_num)

/-- Repeatedly divide `m` by `p` up to `fuel` times while `p ∣ m`. -/
@[expose] def stripPrime (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % p == 0 then stripPrime p fuel (m / p) else m

/-- Base case `fuel = 0` for `stripPrime`. -/
@[simp, grind =] theorem stripPrime_zero (p m : ℕ) : stripPrime p 0 m = m := rfl

/-- Recursive step `fuel + 1` for `stripPrime`. -/
theorem stripPrime_succ (p fuel m : ℕ) :
    stripPrime p (fuel + 1) m = if m % p == 0 then stripPrime p fuel (m / p) else m := rfl

/-- Pure-`Nat` `{2, 3, 5, 7}`-smoothness checker using fuel `120` per prime factor (exact for all
natural numbers `m < 2 ^ 120`). -/
@[expose] def isSevenSmoothNat (m : ℕ) : Bool :=
  if m == 0 then false
  else stripPrime 7 120 (stripPrime 5 120 (stripPrime 3 120 (stripPrime 2 120 m))) == 1

/-- Definitional formula for `isSevenSmoothNat`. -/
theorem isSevenSmoothNat_def (m : ℕ) :
    isSevenSmoothNat m =
      if m == 0 then false
      else stripPrime 7 120 (stripPrime 5 120 (stripPrime 3 120 (stripPrime 2 120 m))) == 1 := rfl

private lemma exists_pow_mul_stripPrime (p fuel m : ℕ) :
    ∃ e : ℕ, m = p ^ e * stripPrime p fuel m := by
  induction fuel generalizing m with
  | zero => exact ⟨0, by simp⟩
  | succ f ih =>
    rw [stripPrime_succ]
    by_cases hmod : m % p = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (beq_iff_eq.mpr hmod) h]
      obtain ⟨e, he⟩ := ih (m / p)
      refine ⟨e + 1, ?_⟩
      nth_rw 1 [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), he, ← mul_assoc, ← pow_succ']
    · exact ⟨0, by rw [ite_eq_right_iff.mpr fun h ↦ absurd (beq_iff_eq.mp h) hmod]; simp⟩

private lemma stripPrime_pow_mul {p fuel a r : ℕ} (hp : 1 < p) (hndvd : ¬ p ∣ r)
    (ha : a ≤ fuel) : stripPrime p fuel (p ^ a * r) = r := by
  induction a generalizing fuel with
  | zero =>
    rw [pow_zero, one_mul]; cases fuel with
    | zero => rfl
    | succ f =>
      rw [stripPrime_succ, ite_eq_right_iff.mpr fun h ↦
        absurd h fun h' ↦ hndvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h'))]
  | succ a ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hmod : (p ^ (a + 1) * r) % p == 0 :=
      beq_iff_eq.mpr (by rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right p _)
    rw [stripPrime_succ, ite_eq_left_iff.mpr fun h ↦ absurd hmod h,
      show p ^ (a + 1) * r / p = p ^ a * r by
        rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by omega)]]
    exact ih (by omega)

private lemma sevenSmooth_tail_coprime (b c d : ℕ) :
    ¬ 2 ∣ 3 ^ b * 5 ^ c * 7 ^ d ∧ ¬ 3 ∣ 5 ^ c * 7 ^ d ∧ ¬ 5 ∣ 7 ^ d ∧ ¬ 7 ∣ 1 := by
  have ndvd {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ¬ p ∣ q ^ e := fun h ↦
    (Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h) |>.elim hp.ne_one hne
  have hp7 : Nat.Prime 7 := by decide
  refine ⟨?_, ?_, ndvd Nat.prime_five hp7 (by decide), by decide⟩
  · simp [Nat.prime_two.dvd_mul, ndvd Nat.prime_two Nat.prime_three (by decide),
      ndvd Nat.prime_two Nat.prime_five (by decide), ndvd Nat.prime_two hp7 (by decide)]
  · simp [Nat.prime_three.dvd_mul, ndvd Nat.prime_three Nat.prime_five (by decide),
      ndvd Nat.prime_three hp7 (by decide)]

private lemma sevenSmooth_exponents_le {m a b c d : ℕ} (hm : m < 2 ^ 120)
    (h : m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) : a ≤ 120 ∧ b ≤ 120 ∧ c ≤ 120 ∧ d ≤ 120 := by
  have hm0 : 0 < m := by rw [h]; positivity
  have hlt (p x : ℕ) (hp : 2 ≤ p) (hd : p ^ x ∣ m) : x ≤ 120 :=
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left hp x).trans_lt
      ((Nat.le_of_dvd hm0 hd).trans_lt hm))).le
  exact ⟨hlt 2 a (by decide)
      (h.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _),
    hlt 3 b (by decide) (h.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
    hlt 5 c (by decide) (h.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    hlt 7 d (by decide) (h.symm ▸ dvd_mul_left _ _)⟩

/-- If `isSevenSmoothNat m = true`, then `m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` for some
`a, b, c, d : ℕ`. -/
theorem exists_sevenSmooth_of_isSevenSmoothNat {m : ℕ} (h : isSevenSmoothNat m = true) :
    ∃ a b c d : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  rw [isSevenSmoothNat_def] at h
  by_cases hm0 : m = 0
  · simp [hm0] at h
  · simp only [beq_iff_eq, hm0, ↓reduceIte] at h
    obtain ⟨a, ha⟩ := exists_pow_mul_stripPrime 2 120 m
    obtain ⟨b, hb⟩ := exists_pow_mul_stripPrime 3 120 (stripPrime 2 120 m)
    obtain ⟨c, hc⟩ := exists_pow_mul_stripPrime 5 120 (stripPrime 3 120 (stripPrime 2 120 m))
    obtain ⟨d, hd⟩ := exists_pow_mul_stripPrime 7 120
      (stripPrime 5 120 (stripPrime 3 120 (stripPrime 2 120 m)))
    exact ⟨a, b, c, d, by rw [ha, hb, hc, hd, h]; ring⟩

/-- For `m < 2 ^ 120`, `isSevenSmoothNat m = true` if and only if
`m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` for some `a, b, c, d : ℕ`. -/
theorem isSevenSmoothNat_iff_of_lt {m : ℕ} (hm : m < 2 ^ 120) :
    isSevenSmoothNat m = true ↔ ∃ a b c d : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  refine ⟨exists_sevenSmooth_of_isSevenSmoothNat, ?_⟩
  rintro ⟨a, b, c, d, rfl⟩
  obtain ⟨ha, hb, hc, hd⟩ := sevenSmooth_exponents_le hm rfl
  obtain ⟨h2, h3, h5, h7⟩ := sevenSmooth_tail_coprime b c d
  have hne : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≠ 0 := by positivity
  rw [isSevenSmoothNat_def, ite_eq_right_iff.mpr fun h ↦ absurd (beq_iff_eq.mp h) hne,
    beq_iff_eq, show 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d = 2 ^ a * (3 ^ b * 5 ^ c * 7 ^ d) by ring,
    stripPrime_pow_mul (by decide) h2 ha,
    show 3 ^ b * 5 ^ c * 7 ^ d = 3 ^ b * (5 ^ c * 7 ^ d) by ring,
    stripPrime_pow_mul (by decide) h3 hb, stripPrime_pow_mul (by decide) h5 hc,
    show 7 ^ d = 7 ^ d * 1 by ring]
  exact stripPrime_pow_mul (by decide) h7 hd

private lemma prime_pow_mul_inj {p a₁ a₂ r₁ r₂ : ℕ} (hp : p.Prime)
    (h1 : ¬ p ∣ r₁) (h2 : ¬ p ∣ r₂) (heq : p ^ a₁ * r₁ = p ^ a₂ * r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using heq
    | succ b => exact absurd ⟨p ^ b * r₂, by
        rw [← one_mul r₁, ← pow_zero p, heq, pow_succ']; ring⟩ h1
  | succ a ih =>
    cases a₂ with
    | zero => exact absurd ⟨p ^ a * r₁, by
        rw [← one_mul r₂, ← pow_zero p, ← heq, pow_succ']; ring⟩ h2
    | succ b =>
      have h' : p ^ a * r₁ = p ^ b * r₂ :=
        Nat.mul_left_cancel hp.pos (by simpa [pow_succ', mul_assoc] using heq)
      exact (ih h').imp (congr_arg Nat.succ) id

private lemma sevenSmooth_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (heq : 2 ^ a₁ * 3 ^ b₁ * 5 ^ c₁ * 7 ^ d₁ = 2 ^ a₂ * 3 ^ b₂ * 5 ^ c₂ * 7 ^ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  obtain ⟨h2₁, h3₁, h5₁, _⟩ := sevenSmooth_tail_coprime b₁ c₁ d₁
  obtain ⟨h2₂, h3₂, h5₂, _⟩ := sevenSmooth_tail_coprime b₂ c₂ d₂
  obtain ⟨rfl, h357⟩ := prime_pow_mul_inj Nat.prime_two h2₁ h2₂ (by simpa [mul_assoc] using heq)
  obtain ⟨rfl, h57⟩ := prime_pow_mul_inj Nat.prime_three h3₁ h3₂
    (by simpa [mul_assoc] using h357)
  obtain ⟨rfl, h7⟩ := prime_pow_mul_inj Nat.prime_five h5₁ h5₂ h57
  exact ⟨rfl, rfl, rfl, Nat.pow_right_injective (by decide : 1 < 7) h7⟩

/-- Check consecutive `k`-Pell values starting at `n` so any `{2, 3, 5, 7}`-smooth entry with
`k + 2 ≤ n` belongs to `{(2, 4), (2, 6), (3, 6), (5, 10)}`. -/
@[expose] def checkKPellRowFrom (k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps =>
    (if k + 2 ≤ n then
      if isSevenSmoothNat p then
        (k == 2 && (n == 4 || n == 6)) || (k == 3 && n == 6) || (k == 5 && n == 10)
      else true
    else true) && checkKPellRowFrom k (n + 1) ps

/-- Check row `k` up to `maxN` for `{2, 3, 5, 7}`-smooth `k`-Pell numbers (`k + 2 ≤ n ≤ maxN`). -/
@[expose] def checkKPellRow (k maxN : ℕ) : Bool :=
  if k + 2 ≤ maxN then checkKPellRowFrom k 0 (kPellNatList k maxN) else true

/-- Definitional formula for `checkKPellRow`. -/
theorem checkKPellRow_def (k maxN : ℕ) :
    checkKPellRow k maxN =
      if k + 2 ≤ maxN then checkKPellRowFrom k 0 (kPellNatList k maxN) else true := rfl

/-- Pure-`Nat` finite checker verifying that for all `2 ≤ k ≤ maxK` and `k + 2 ≤ n ≤ maxN`,
every `{2, 3, 5, 7}`-smooth $k$-generalized Pell number $P_n^{(k)}$ satisfies
`(k, n) ∈ {(2, 4), (2, 6), (3, 6), (5, 10)}`. -/
@[expose] def checkSmallKPellRange (maxK maxN : ℕ) : Bool :=
  match maxK with
  | 0 => true
  | 1 => true
  | k + 2 => checkKPellRow (k + 2) maxN && checkSmallKPellRange (k + 1) maxN

private lemma checkKPellRowFrom_sound {k start : ℕ} {l : List ℕ}
    (h : checkKPellRowFrom k start l = true) {i : ℕ} (hi : i < l.length)
    (hkn : k + 2 ≤ start + i) (hs : isSevenSmoothNat l[i] = true) :
    (k = 2 ∧ (start + i = 4 ∨ start + i = 6)) ∨
      (k = 3 ∧ start + i = 6) ∨ (k = 5 ∧ start + i = 10) := by
  induction l generalizing start i with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [checkKPellRowFrom, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hkn ⊢; simp only [List.getElem_cons_zero] at hs
      have hok := h.1
      simp only [hkn, ↓reduceIte, hs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
      simpa only [or_assoc] using hok
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hs
      simpa only [show start + 1 + j = start + (j + 1) by omega] using ih h.2 hi (by omega) hs

private lemma checkSmallKPellRange_sound {maxK maxN k n : ℕ}
    (hcheck : checkSmallKPellRange maxK maxN = true)
    (hk2 : 2 ≤ k) (hkMax : k ≤ maxK) (hkn : k + 2 ≤ n) (hnMax : n ≤ maxN)
    (hs : isSevenSmoothNat (kPellStdSeq k n).toNat = true) :
    (k = 2 ∧ (n = 4 ∨ n = 6)) ∨ (k = 3 ∧ n = 6) ∨ (k = 5 ∧ n = 10) := by
  have hrow : checkKPellRow k maxN = true := by
    induction maxK with
    | zero => omega
    | succ m ih =>
      rcases m with _ | r
      · omega
      · rw [checkSmallKPellRange, Bool.and_eq_true] at hcheck
        rcases eq_or_lt_of_le hkMax with rfl | _
        · exact hcheck.1
        · exact ih hcheck.2 (by omega)
  have hle : k + 2 ≤ maxN := by omega
  rw [checkKPellRow_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
    kPellNatList_eq_map_range hk2 maxN] at hrow
  have hn_len : n < ((List.range (maxN + 1)).map fun m : ℕ ↦ (kPellStdSeq k m).toNat).length := by
    rw [List.length_map, List.length_range]; omega
  simpa using checkKPellRowFrom_sound hrow hn_len (by omega)
    (by simpa [List.getElem_map, List.getElem_range] using hs)

/-- Kernel verification of `checkSmallKPellRange 60 60 = true`. -/
theorem checkSmallKPellRange_sixty : checkSmallKPellRange 60 60 = true := by decide +kernel

private lemma kPellStdSeq_eq_of_natList {k maxN n val : ℕ} (hk : 2 ≤ k) (hn : n ≤ maxN)
    (hget : (kPellNatList k maxN)[n]? = some val) : kPellStdSeq k n = val := by
  rw [kPellNatList_eq_map_range hk maxN, List.getElem?_map,
    List.getElem?_range (by omega)] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  have hnonneg : 0 ≤ kPellStdSeq k n := kPellStdSeq_nonneg k n; omega

/-- Explicit witness $P_4^{(2)} = 12$. -/
theorem kPellStdSeq_two_four : kPellStdSeq 2 4 = 12 :=
  kPellStdSeq_eq_of_natList (maxN := 10) (by decide) (by decide) (by decide)

/-- Explicit witness $P_6^{(2)} = 70$. -/
theorem kPellStdSeq_two_six : kPellStdSeq 2 6 = 70 :=
  kPellStdSeq_eq_of_natList (maxN := 10) (by decide) (by decide) (by decide)

/-- Explicit witness $P_6^{(3)} = 84$. -/
theorem kPellStdSeq_three_six : kPellStdSeq 3 6 = 84 :=
  kPellStdSeq_eq_of_natList (maxN := 10) (by decide) (by decide) (by decide)

/-- Explicit witness $P_{10}^{(5)} = 4116$. -/
theorem kPellStdSeq_five_ten : kPellStdSeq 5 10 = 4116 :=
  kPellStdSeq_eq_of_natList (maxN := 10) (by decide) (by decide) (by decide)

private lemma eq_exponents_of_eq {m a b c d : ℕ} (a₀ b₀ c₀ d₀ : ℕ)
    (hm₀ : m = 2 ^ a₀ * 3 ^ b₀ * 5 ^ c₀ * 7 ^ d₀)
    (hm : (m : ℤ) = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    a = a₀ ∧ b = b₀ ∧ c = c₀ ∧ d = d₀ := by
  have hm_nat : m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by exact_mod_cast hm
  exact (sevenSmooth_inj (hm₀.symm.trans hm_nat)).imp
    Eq.symm (And.imp Eq.symm (And.imp Eq.symm Eq.symm))

/-- Complete classification of $\{2, 3, 5, 7\}$-smooth $k$-generalized Pell numbers
$P_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ in the small-index range $2 \le k \le 60$ and
$4 \le n \le 60$. -/
theorem kPellStdSeq_eq_sevenSmooth_of_le_sixty {k n a b c d : ℕ}
    (hk2 : 2 ≤ k) (hk60 : k ≤ 60) (hn4 : 4 ≤ n) (hn60 : n ≤ 60)
    (h : kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (k = 2 ∧ n = 4 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
    (k = 3 ∧ n = 6 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
    (k = 5 ∧ n = 10 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) := by
  have hkn : k + 2 ≤ n := add_one_lt_of_kPellStdSeq_eq_sevenSmooth hn4 h
  have hnonneg : 0 ≤ kPellStdSeq k n := kPellStdSeq_nonneg k n
  have hnat : (kPellStdSeq k n).toNat = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
    exact_mod_cast (by push_cast; rw [Int.toNat_of_nonneg hnonneg, h] :
      ((kPellStdSeq k n).toNat : ℤ) = ((2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d : ℕ) : ℤ))
  have hs : isSevenSmoothNat (kPellStdSeq k n).toNat = true :=
    (isSevenSmoothNat_iff_of_lt (kPellStdSeq_toNat_lt_two_pow hk2 hn60)).mpr ⟨a, b, c, d, hnat⟩
  rcases checkSmallKPellRange_sound checkSmallKPellRange_sixty hk2 hk60 hkn hn60 hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      eq_exponents_of_eq 2 1 0 0 (by decide) (kPellStdSeq_two_four.symm.trans h)
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      eq_exponents_of_eq 1 0 1 1 (by decide) (kPellStdSeq_two_six.symm.trans h)
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      eq_exponents_of_eq 2 1 0 1 (by decide) (kPellStdSeq_three_six.symm.trans h)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      eq_exponents_of_eq 2 1 0 3 (by decide) (kPellStdSeq_five_ten.symm.trans h)
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- Biconditional small-index classification of $\{2, 3, 5, 7\}$-smooth $k$-generalized Pell
numbers for $2 \le k \le 60$ and $4 \le n \le 60$. -/
theorem kPellStdSeq_eq_sevenSmooth_iff_of_le_sixty {k n a b c d : ℕ}
    (hk2 : 2 ≤ k) (hk60 : k ≤ 60) (hn4 : 4 ≤ n) (hn60 : n ≤ 60) :
    kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      (k = 2 ∧ n = 4 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
      (k = 3 ∧ n = 6 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
      (k = 5 ∧ n = 10 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) := by
  refine ⟨kPellStdSeq_eq_sevenSmooth_of_le_sixty hk2 hk60 hn4 hn60, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) <;>
    simp [kPellStdSeq_two_four, kPellStdSeq_two_six, kPellStdSeq_three_six, kPellStdSeq_five_ten]

end Papers.arxiv_2504_19052
