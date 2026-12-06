module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Wouter van Doorn,
"Resolution of two conjectures by Erdős and Hall concerning separable numbers",
arXiv:2510.19727 (v1), https://arxiv.org/abs/2510.19727.
Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max

/-!
# Interlocking Pairs, Separable Numbers, and Divisor-Count Comparison

This module defines interlocking pairs of positive integers, separable positive integers, and the
counting function $A(x)$ of separable integers up to $x$, following Erdős and Hall (1978) and
Cambie and van Doorn (`arXiv:2510.19727v1`). It establishes basic structural properties—symmetry,
characterization via consecutive divisors larger than $1$, coprimality of distinct interlocking
integers, concrete examples refuting an assertion from Erdős and Hall (1978) on prime-indexed
powers of two—and proves the divisor-count comparison between interlocking integers ordered by
their least prime factors.

## Main declarations

* `Papers.arxiv_2510_19727.AreInterlocking`: interlocking relation on pairs of positive integers
  `(m, n)`.
* `Papers.arxiv_2510_19727.areInterlocking_iff_consecutive`: equivalence with checking only
  consecutive divisors strictly greater than `1`.
* `Papers.arxiv_2510_19727.AreInterlocking.not_dvd_and_dvd_of_ne`,
  `Papers.arxiv_2510_19727.AreInterlocking.coprime_of_ne`: distinct interlocking integers share
  no divisor greater than `1`, hence are coprime.
* `Papers.arxiv_2510_19727.IsSeparable`: predicate that a positive integer belongs to an
  interlocking pair.
* `Papers.arxiv_2510_19727.exists_prime_succ_ge_five_isSeparable_two_pow`: existence of `k` with
  `k + 1 ≥ 5` prime such that `2 ^ k` is separable (`k = 6`, witnessed by `(63, 64)`).
* `Papers.arxiv_2510_19727.separableCount`: the counting function $A(x)$ of separable integers
  in `[1, ⌊x⌋₊]`.
* `Papers.arxiv_2510_19727.AreInterlocking.card_divisors_eq_of_lt`,
  `Papers.arxiv_2510_19727.AreInterlocking.card_divisors_eq_pred_of_gt`,
  `Papers.arxiv_2510_19727.AreInterlocking.card_divisors_add_one_eq_of_gt`,
  `Papers.arxiv_2510_19727.AreInterlocking.card_divisors_of_minFac_lt`,
  `Papers.arxiv_2510_19727.AreInterlocking.card_divisors_mem_pair_of_minFac_lt`: comparison of
  `τ(m)` and `τ(n)` when `n.minFac < m.minFac`.

## Source correspondence

* Abstract (`arXiv:2510.19727v1`, lines 72–73): `areInterlocking_iff_consecutive`, `IsSeparable`.
* Section 1 (`\label{sec:intro}`, lines 78–83): `AreInterlocking`, `areInterlocking_63_64`,
  `IsSeparable`, `isSeparable_63`, `isSeparable_64`,
  `exists_prime_succ_ge_five_isSeparable_two_pow`, `separableCount`.
* Section 2, Lemma 1 (`\label{lem:tau}`, lines 93–103):
  `AreInterlocking.card_divisors_eq_of_lt`, `AreInterlocking.card_divisors_eq_pred_of_gt`,
  `AreInterlocking.card_divisors_add_one_eq_of_gt`, `AreInterlocking.card_divisors_of_minFac_lt`,
  `AreInterlocking.card_divisors_mem_pair_of_minFac_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_19727

/-! ### Interlocking pairs -/

/-- Two positive integers `m` and `n` interlock if strictly between any two divisors of `n` greater
than `1` there lies a divisor of `m`, and strictly between any two divisors of `m` greater than `1`
there lies a divisor of `n`. -/
@[expose] def AreInterlocking (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧
    (∀ d₁ ∈ n.divisors, ∀ d₂ ∈ n.divisors, 1 < d₁ → d₁ < d₂ →
      ∃ d ∈ m.divisors, d₁ < d ∧ d < d₂) ∧
    (∀ d₁ ∈ m.divisors, ∀ d₂ ∈ m.divisors, 1 < d₁ → d₁ < d₂ →
      ∃ d ∈ n.divisors, d₁ < d ∧ d < d₂)

lemma areInterlocking_def (m n : ℕ) :
    AreInterlocking m n =
      (0 < m ∧ 0 < n ∧
        (∀ d₁ ∈ n.divisors, ∀ d₂ ∈ n.divisors, 1 < d₁ → d₁ < d₂ →
          ∃ d ∈ m.divisors, d₁ < d ∧ d < d₂) ∧
        (∀ d₁ ∈ m.divisors, ∀ d₂ ∈ m.divisors, 1 < d₁ → d₁ < d₂ →
          ∃ d ∈ n.divisors, d₁ < d ∧ d < d₂)) :=
  rfl

@[grind =]
lemma areInterlocking_iff {m n : ℕ} :
    AreInterlocking m n ↔
      0 < m ∧ 0 < n ∧
        (∀ d₁ ∈ n.divisors, ∀ d₂ ∈ n.divisors, 1 < d₁ → d₁ < d₂ →
          ∃ d ∈ m.divisors, d₁ < d ∧ d < d₂) ∧
        (∀ d₁ ∈ m.divisors, ∀ d₂ ∈ m.divisors, 1 < d₁ → d₁ < d₂ →
          ∃ d ∈ n.divisors, d₁ < d ∧ d < d₂) :=
  Iff.rfl

/-- Decidability of `AreInterlocking` via bounded quantification over finite divisor sets. -/
instance instDecidableAreInterlocking (m n : ℕ) : Decidable (AreInterlocking m n) :=
  inferInstanceAs (Decidable
    (0 < m ∧ 0 < n ∧
      (∀ d₁ ∈ n.divisors, ∀ d₂ ∈ n.divisors, 1 < d₁ → d₁ < d₂ →
        ∃ d ∈ m.divisors, d₁ < d ∧ d < d₂) ∧
      (∀ d₁ ∈ m.divisors, ∀ d₂ ∈ m.divisors, 1 < d₁ → d₁ < d₂ →
        ∃ d ∈ n.divisors, d₁ < d ∧ d < d₂)))

/-- The interlocking relation on positive integers is symmetric. -/
theorem AreInterlocking.symm {m n : ℕ} (h : AreInterlocking m n) : AreInterlocking n m :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry equivalence for `AreInterlocking`. -/
theorem areInterlocking_comm {m n : ℕ} : AreInterlocking m n ↔ AreInterlocking n m :=
  ⟨AreInterlocking.symm, AreInterlocking.symm⟩

/-- The left member of an interlocking pair is positive. -/
theorem AreInterlocking.pos_left {m n : ℕ} (h : AreInterlocking m n) : 0 < m :=
  h.1

/-- The right member of an interlocking pair is positive. -/
theorem AreInterlocking.pos_right {m n : ℕ} (h : AreInterlocking m n) : 0 < n :=
  h.2.1

/-- The left member of an interlocking pair is nonzero. -/
theorem AreInterlocking.ne_zero_left {m n : ℕ} (h : AreInterlocking m n) : m ≠ 0 :=
  h.pos_left.ne'

/-- The right member of an interlocking pair is nonzero. -/
theorem AreInterlocking.ne_zero_right {m n : ℕ} (h : AreInterlocking m n) : n ≠ 0 :=
  h.pos_right.ne'

@[simp]
lemma not_areInterlocking_zero_left (n : ℕ) : ¬ AreInterlocking 0 n :=
  fun h ↦ Nat.lt_irrefl 0 h.pos_left

@[simp]
lemma not_areInterlocking_zero_right (m : ℕ) : ¬ AreInterlocking m 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos_right

/-- Between any two divisors `1 < d₁ < d₂` of `m` in an interlocking pair `(m, n)`, there lies a
divisor of `n`. -/
theorem AreInterlocking.exists_mem_divisors_right {m n d₁ d₂ : ℕ} (h : AreInterlocking m n)
    (hd₁ : d₁ ∈ m.divisors) (hd₂ : d₂ ∈ m.divisors) (h1 : 1 < d₁) (hlt : d₁ < d₂) :
    ∃ d ∈ n.divisors, d₁ < d ∧ d < d₂ :=
  h.2.2.2 d₁ hd₁ d₂ hd₂ h1 hlt

/-- Between any two divisors `1 < d₁ < d₂` of `n` in an interlocking pair `(m, n)`, there lies a
divisor of `m`. -/
theorem AreInterlocking.exists_mem_divisors_left {m n d₁ d₂ : ℕ} (h : AreInterlocking m n)
    (hd₁ : d₁ ∈ n.divisors) (hd₂ : d₂ ∈ n.divisors) (h1 : 1 < d₁) (hlt : d₁ < d₂) :
    ∃ d ∈ m.divisors, d₁ < d ∧ d < d₂ :=
  h.2.2.1 d₁ hd₁ d₂ hd₂ h1 hlt

/-- Divisibility form of `AreInterlocking.exists_mem_divisors_right`: between any two divisors
`1 < d₁ < d₂` of `m`, there lies a divisor of `n`. -/
theorem AreInterlocking.exists_dvd_right {m n d₁ d₂ : ℕ} (h : AreInterlocking m n)
    (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m) (h1 : 1 < d₁) (hlt : d₁ < d₂) :
    ∃ d, d ∣ n ∧ d₁ < d ∧ d < d₂ := by
  obtain ⟨d, hd, hlt₁, hlt₂⟩ := h.exists_mem_divisors_right
    (Nat.mem_divisors.mpr ⟨hd₁, h.ne_zero_left⟩)
    (Nat.mem_divisors.mpr ⟨hd₂, h.ne_zero_left⟩) h1 hlt
  exact ⟨d, (Nat.mem_divisors.mp hd).1, hlt₁, hlt₂⟩

/-- Divisibility form of `AreInterlocking.exists_mem_divisors_left`: between any two divisors
`1 < d₁ < d₂` of `n`, there lies a divisor of `m`. -/
theorem AreInterlocking.exists_dvd_left {m n d₁ d₂ : ℕ} (h : AreInterlocking m n)
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (h1 : 1 < d₁) (hlt : d₁ < d₂) :
    ∃ d, d ∣ m ∧ d₁ < d ∧ d < d₂ :=
  h.symm.exists_dvd_right hd₁ hd₂ h1 hlt

/-- Characterization of `AreInterlocking` directly in terms of divisibility (`∣`). -/
theorem areInterlocking_iff_dvd {m n : ℕ} :
    AreInterlocking m n ↔
      0 < m ∧ 0 < n ∧
        (∀ d₁ d₂ : ℕ, d₁ ∣ n → d₂ ∣ n → 1 < d₁ → d₁ < d₂ →
          ∃ d, d ∣ m ∧ d₁ < d ∧ d < d₂) ∧
        (∀ d₁ d₂ : ℕ, d₁ ∣ m → d₂ ∣ m → 1 < d₁ → d₁ < d₂ →
          ∃ d, d ∣ n ∧ d₁ < d ∧ d < d₂) := by
  refine ⟨fun h ↦ ⟨h.pos_left, h.pos_right,
    fun d₁ d₂ hd₁ hd₂ h1 hlt ↦ h.exists_dvd_left hd₁ hd₂ h1 hlt,
    fun d₁ d₂ hd₁ hd₂ h1 hlt ↦ h.exists_dvd_right hd₁ hd₂ h1 hlt⟩, ?_⟩
  rintro ⟨hm, hn, hleft, hright⟩
  refine ⟨hm, hn, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ h1 hlt
    obtain ⟨d, hd, hlt₁, hlt₂⟩ :=
      hleft d₁ d₂ (Nat.mem_divisors.mp hd₁).1 (Nat.mem_divisors.mp hd₂).1 h1 hlt
    exact ⟨d, Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩, hlt₁, hlt₂⟩
  · intro d₁ hd₁ d₂ hd₂ h1 hlt
    obtain ⟨d, hd, hlt₁, hlt₂⟩ :=
      hright d₁ d₂ (Nat.mem_divisors.mp hd₁).1 (Nat.mem_divisors.mp hd₂).1 h1 hlt
    exact ⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hlt₁, hlt₂⟩

private lemma exists_between_of_consecutive {A B : Finset ℕ}
    (hconsec : ∀ d₁ ∈ A, ∀ d₂ ∈ A, 1 < d₁ → d₁ < d₂ →
      (∀ x ∈ A, d₁ < x → d₂ ≤ x) → ∃ d ∈ B, d₁ < d ∧ d < d₂)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ A) (hd₂ : d₂ ∈ A) (h1 : 1 < d₁) (hlt : d₁ < d₂) :
    ∃ d ∈ B, d₁ < d ∧ d < d₂ := by
  let S := A.filter (d₁ < ·)
  have hS : S.Nonempty := ⟨d₂, Finset.mem_filter.mpr ⟨hd₂, hlt⟩⟩
  let d₂' := S.min' hS
  have hd₂'_mem : d₂' ∈ S := Finset.min'_mem S hS
  obtain ⟨hd₂'_A, hd₁_lt⟩ := Finset.mem_filter.mp hd₂'_mem
  have hd₂'_le : d₂' ≤ d₂ := Finset.min'_le S d₂ (Finset.mem_filter.mpr ⟨hd₂, hlt⟩)
  obtain ⟨d, hdB, hlt₁, hlt₂⟩ := hconsec d₁ hd₁ d₂' hd₂'_A h1 hd₁_lt
    (fun x hxA hdx ↦ Finset.min'_le S x (Finset.mem_filter.mpr ⟨hxA, hdx⟩))
  exact ⟨d, hdB, hlt₁, lt_of_lt_of_le hlt₂ hd₂'_le⟩

/-- Two positive integers interlock if and only if between every pair of consecutive divisors
greater than `1` of each there lies a divisor of the other. -/
theorem areInterlocking_iff_consecutive {m n : ℕ} :
    AreInterlocking m n ↔
      0 < m ∧ 0 < n ∧
        (∀ d₁ ∈ n.divisors, ∀ d₂ ∈ n.divisors, 1 < d₁ → d₁ < d₂ →
          (∀ x ∈ n.divisors, d₁ < x → d₂ ≤ x) → ∃ d ∈ m.divisors, d₁ < d ∧ d < d₂) ∧
        (∀ d₁ ∈ m.divisors, ∀ d₂ ∈ m.divisors, 1 < d₁ → d₁ < d₂ →
          (∀ x ∈ m.divisors, d₁ < x → d₂ ≤ x) → ∃ d ∈ n.divisors, d₁ < d ∧ d < d₂) := by
  refine ⟨fun h ↦ ⟨h.pos_left, h.pos_right,
    fun d₁ hd₁ d₂ hd₂ h1 hlt _ ↦ h.exists_mem_divisors_left hd₁ hd₂ h1 hlt,
    fun d₁ hd₁ d₂ hd₂ h1 hlt _ ↦ h.exists_mem_divisors_right hd₁ hd₂ h1 hlt⟩, ?_⟩
  rintro ⟨hm, hn, hleft, hright⟩
  exact ⟨hm, hn,
    fun _ hd₁ _ hd₂ h1 hlt ↦ exists_between_of_consecutive hleft hd₁ hd₂ h1 hlt,
    fun _ hd₁ _ hd₂ h1 hlt ↦ exists_between_of_consecutive hright hd₁ hd₂ h1 hlt⟩

private lemma not_dvd_and_dvd_of_lt {m n d : ℕ} (h : AreInterlocking m n)
    (hd : 1 < d) (hdm : d ∣ m) (hdn : d ∣ n) (hlt : d < m) : False := by
  let S := m.divisors.filter (d < ·)
  have hm_mem : m ∈ S :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ dvd_rfl, h.ne_zero_left⟩, hlt⟩
  let d₂ := S.min' ⟨m, hm_mem⟩
  have hd₂_mem : d₂ ∈ S := Finset.min'_mem S ⟨m, hm_mem⟩
  obtain ⟨hd₂_div, hd_lt_d₂⟩ := Finset.mem_filter.mp hd₂_mem
  have hd_mem_m : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hdm, h.ne_zero_left⟩
  have hd_mem_n : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdn, h.ne_zero_right⟩
  obtain ⟨x, hx_div, hd_lt_x, hx_lt_d₂⟩ :=
    h.exists_mem_divisors_right hd_mem_m hd₂_div hd hd_lt_d₂
  obtain ⟨y, hy_div, hd_lt_y, hy_lt_x⟩ :=
    h.exists_mem_divisors_left hd_mem_n hx_div hd hd_lt_x
  have hd₂_le_y : d₂ ≤ y := Finset.min'_le S y (Finset.mem_filter.mpr ⟨hy_div, hd_lt_y⟩)
  omega

/-- Distinct interlocking integers cannot share any common divisor strictly greater than `1`. -/
theorem AreInterlocking.not_dvd_and_dvd_of_ne {m n d : ℕ} (h : AreInterlocking m n)
    (hne : m ≠ n) (hd : 1 < d) (hdm : d ∣ m) (hdn : d ∣ n) : False := by
  have hle_m : d ≤ m := Nat.le_of_dvd h.pos_left hdm
  have hle_n : d ≤ n := Nat.le_of_dvd h.pos_right hdn
  rcases lt_or_eq_of_le hle_m with hlt_m | rfl
  · exact not_dvd_and_dvd_of_lt h hd hdm hdn hlt_m
  · have hlt_n : d < n := lt_of_le_of_ne hle_n hne
    exact not_dvd_and_dvd_of_lt h.symm hd hdn hdm hlt_n

/-- Any two distinct interlocking integers are coprime. -/
theorem AreInterlocking.coprime_of_ne {m n : ℕ} (h : AreInterlocking m n) (hne : m ≠ n) :
    m.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hgcd_ne
  have hgcd_pos : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n h.pos_left
  exact h.not_dvd_and_dvd_of_ne hne (by omega) (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)

/-- The integers `63` and `64` form an interlocking pair. -/
theorem areInterlocking_63_64 : AreInterlocking 63 64 := by decide

/-- The integers `3` and `4` form an interlocking pair. -/
theorem areInterlocking_3_4 : AreInterlocking 3 4 := by decide

/-- The integers `2` and `4` do not interlock. -/
theorem not_areInterlocking_2_4 : ¬ AreInterlocking 2 4 := by decide

/-! ### Separable numbers and counting function -/

/-- A positive integer `n` is separable if there exists `m` such that `m` and `n` interlock. -/
@[expose] def IsSeparable (n : ℕ) : Prop :=
  ∃ m : ℕ, AreInterlocking m n

lemma isSeparable_def (n : ℕ) : IsSeparable n = (∃ m : ℕ, AreInterlocking m n) :=
  rfl

@[grind =]
lemma isSeparable_iff {n : ℕ} : IsSeparable n ↔ ∃ m : ℕ, AreInterlocking m n :=
  Iff.rfl

/-- The left member of an interlocking pair is separable. -/
theorem AreInterlocking.isSeparable_left {m n : ℕ} (h : AreInterlocking m n) : IsSeparable m :=
  ⟨n, h.symm⟩

/-- The right member of an interlocking pair is separable. -/
theorem AreInterlocking.isSeparable_right {m n : ℕ} (h : AreInterlocking m n) : IsSeparable n :=
  ⟨m, h⟩

/-- Every separable integer is positive. -/
theorem IsSeparable.pos {n : ℕ} (h : IsSeparable n) : 0 < n := by
  rcases h with ⟨m, hm⟩
  exact hm.pos_right

/-- Every separable integer is nonzero. -/
theorem IsSeparable.ne_zero {n : ℕ} (h : IsSeparable n) : n ≠ 0 :=
  h.pos.ne'

@[simp]
lemma not_isSeparable_zero : ¬ IsSeparable 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- The integer `63` is separable, witnessed by `(64, 63)`. -/
theorem isSeparable_63 : IsSeparable 63 :=
  areInterlocking_63_64.isSeparable_left

/-- The integer `64` is separable, witnessed by `(63, 64)`. -/
theorem isSeparable_64 : IsSeparable 64 :=
  areInterlocking_63_64.isSeparable_right

/-- There exists `k` with `k + 1 ≥ 5` prime such that `2 ^ k` is separable
(`k = 6`, `2 ^ 6 = 64`). -/
theorem exists_prime_succ_ge_five_isSeparable_two_pow :
    ∃ k : ℕ, 5 ≤ k + 1 ∧ (k + 1).Prime ∧ IsSeparable (2 ^ k) :=
  ⟨6, by decide, by decide, isSeparable_64⟩

/-- The counting function `A(x)` of separable positive integers at most `x`. -/
@[expose] noncomputable def separableCount (x : ℝ) : ℕ :=
  (Set.Icc 1 ⌊x⌋₊ ∩ {n : ℕ | IsSeparable n}).ncard

lemma separableCount_def (x : ℝ) :
    separableCount x = (Set.Icc 1 ⌊x⌋₊ ∩ {n : ℕ | IsSeparable n}).ncard :=
  rfl

@[simp]
lemma separableCount_of_lt_one {x : ℝ} (hx : x < 1) : separableCount x = 0 := by
  rw [separableCount_def, Nat.floor_eq_zero.mpr hx, Set.Icc_eq_empty (by omega), Set.empty_inter,
    Set.ncard_empty]

/-- The counting function `separableCount` is monotone on `ℝ`. -/
theorem separableCount_mono : Monotone separableCount := by
  intro x y hxy
  rw [separableCount_def, separableCount_def]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 ⌊y⌋₊).subset Set.inter_subset_left)
  exact Set.inter_subset_inter_left _ (Set.Icc_subset_Icc_right (Nat.floor_mono hxy))

/-! ### Comparison of divisor counts for interlocking pairs -/

private def gtOneDivisors (k : ℕ) : Finset ℕ :=
  k.divisors.filter (1 < ·)

private lemma mem_gtOneDivisors_iff {k d : ℕ} :
    d ∈ gtOneDivisors k ↔ d ∈ k.divisors ∧ 1 < d :=
  Finset.mem_filter

private lemma self_mem_gtOneDivisors {k : ℕ} (hk : 1 < k) : k ∈ gtOneDivisors k :=
  Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hk⟩

private lemma minFac_mem_gtOneDivisors {k : ℕ} (hk : 1 < k) : k.minFac ∈ gtOneDivisors k :=
  Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd k, by omega⟩, (Nat.minFac_prime (by omega)).one_lt⟩

private lemma divisors_eq_insert_gtOneDivisors {k : ℕ} (hk : 0 < k) :
    k.divisors = insert 1 (gtOneDivisors k) := by
  ext d
  simp only [Finset.mem_insert, mem_gtOneDivisors_iff]
  refine ⟨fun hd ↦ ?_, ?_⟩
  · have hd_le : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rcases eq_or_lt_of_le hd_le with hd1 | hlt
    · exact Or.inl hd1.symm
    · exact Or.inr ⟨hd, hlt⟩
  · rintro (rfl | ⟨hd, -⟩)
    · exact Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
    · exact hd

private lemma card_divisors_eq_card_gtOneDivisors_add_one {k : ℕ} (hk : 0 < k) :
    k.divisors.card = (gtOneDivisors k).card + 1 := by
  have hnotMem : 1 ∉ gtOneDivisors k := by
    simp [mem_gtOneDivisors_iff]
  rw [divisors_eq_insert_gtOneDivisors hk, Finset.card_insert_of_notMem hnotMem]

private def nextDivisor (b x : ℕ) : ℕ :=
  if h : ((gtOneDivisors b).filter (x < ·)).Nonempty then
    ((gtOneDivisors b).filter (x < ·)).min' h
  else 0

private lemma nextDivisor_mem_and_lt {b x : ℕ} (hb : 1 < b) (hxb : x < b) :
    nextDivisor b x ∈ gtOneDivisors b ∧ x < nextDivisor b x ∧
      ∀ z ∈ gtOneDivisors b, x < z → nextDivisor b x ≤ z := by
  have hne : ((gtOneDivisors b).filter (x < ·)).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨self_mem_gtOneDivisors hb, hxb⟩⟩
  have hdef : nextDivisor b x = ((gtOneDivisors b).filter (x < ·)).min' hne := by
    simp [nextDivisor, hne]
  have hmem : nextDivisor b x ∈ (gtOneDivisors b).filter (x < ·) := by
    rw [hdef]
    exact Finset.min'_mem _ hne
  obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hmem
  refine ⟨hdiv, hlt, fun z hz hxz ↦ ?_⟩
  rw [hdef]
  exact Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hz, hxz⟩)

private lemma injOn_nextDivisor {a b : ℕ} (hab : AreInterlocking a b) (hb : 1 < b)
    {S : Finset ℕ} (hS : S ⊆ gtOneDivisors a) (hlt_b : ∀ x ∈ S, x < b) :
    Set.InjOn (nextDivisor b) S := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hx₁_S : x₁ ∈ S := hx₁
  have hx₂_S : x₂ ∈ S := hx₂
  suffices haux : ∀ u ∈ S, ∀ v ∈ S, nextDivisor b u = nextDivisor b v → ¬ (u < v) by
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exact False.elim (haux x₁ hx₁_S x₂ hx₂_S heq hlt)
    · rfl
    · exact False.elim (haux x₂ hx₂_S x₁ hx₁_S heq.symm hgt)
  intro u hu v hv huv huv_lt
  obtain ⟨hu_div, hu_one⟩ := mem_gtOneDivisors_iff.mp (hS hu)
  obtain ⟨hv_div, -⟩ := mem_gtOneDivisors_iff.mp (hS hv)
  obtain ⟨z, hz_div, huz, hzv⟩ := hab.exists_mem_divisors_right hu_div hv_div hu_one huv_lt
  have hz_gt : z ∈ gtOneDivisors b := mem_gtOneDivisors_iff.mpr ⟨hz_div, by omega⟩
  have hu_le : nextDivisor b u ≤ z := (nextDivisor_mem_and_lt hb (hlt_b u hu)).2.2 z hz_gt huz
  have hv_lt : v < nextDivisor b v := (nextDivisor_mem_and_lt hb (hlt_b v hv)).2.1
  omega

private lemma lt_other_of_mem_erase_self {a b x : ℕ} (hab : AreInterlocking a b)
    (hx : x ∈ (gtOneDivisors a).erase a) : x < b := by
  obtain ⟨hx_ne, hx_gt⟩ := Finset.mem_erase.mp hx
  obtain ⟨hx_div, hx_one⟩ := mem_gtOneDivisors_iff.mp hx_gt
  have hx_le_a : x ≤ a := Nat.le_of_dvd hab.pos_left (Nat.mem_divisors.mp hx_div).1
  have hx_lt_a : x < a := lt_of_le_of_ne hx_le_a hx_ne
  have ha_div : a ∈ a.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hab.ne_zero_left⟩
  obtain ⟨z, hz_div, hxz, -⟩ := hab.exists_mem_divisors_right hx_div ha_div hx_one hx_lt_a
  have hz_le_b : z ≤ b := Nat.le_of_dvd hab.pos_right (Nat.mem_divisors.mp hz_div).1
  exact lt_of_lt_of_le hxz hz_le_b

private lemma nextDivisor_mem_erase_minFac {m n y : ℕ} (hn : 1 < n)
    (hmin : n.minFac < m.minFac) (hy : y ∈ gtOneDivisors m) (hyn : y < n) :
    nextDivisor n y ∈ (gtOneDivisors n).erase n.minFac := by
  obtain ⟨hy_div, hy_one⟩ := mem_gtOneDivisors_iff.mp hy
  have hm_le_y : m.minFac ≤ y := Nat.minFac_le_of_dvd hy_one (Nat.mem_divisors.mp hy_div).1
  obtain ⟨hnext_mem, hy_lt_next, -⟩ := nextDivisor_mem_and_lt hn hyn
  exact Finset.mem_erase.mpr ⟨by omega, hnext_mem⟩

private lemma one_lt_left_of_minFac_lt {m n : ℕ} (h : AreInterlocking m n) (hn : 1 < n)
    (hmin : n.minFac < m.minFac) : 1 < m := by
  have hm_pos : 0 < m := h.pos_left
  have hn_min : 2 ≤ n.minFac := (Nat.minFac_prime hn.ne').two_le
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    simp at hmin
    omega
  omega

/-- If `(m, n)` is an interlocking pair with `1 < n`, `n.minFac < m.minFac`, and `n < m`,
then `m` and `n` have the same number of divisors. -/
theorem AreInterlocking.card_divisors_eq_of_lt {m n : ℕ} (hn : 1 < n)
    (h : AreInterlocking m n) (hmin : n.minFac < m.minFac) (hnm : n < m) :
    m.divisors.card = n.divisors.card := by
  have hm : 1 < m := one_lt_left_of_minFac_lt h hn hmin
  rw [card_divisors_eq_card_gtOneDivisors_add_one h.pos_left,
    card_divisors_eq_card_gtOneDivisors_add_one h.pos_right]
  have hDn_lt_m : ∀ x ∈ gtOneDivisors n, x < m := fun x hx ↦ by
    have hx_le : x ≤ n :=
      Nat.le_of_dvd h.pos_right (Nat.mem_divisors.mp (mem_gtOneDivisors_iff.mp hx).1).1
    exact lt_of_le_of_lt hx_le hnm
  have hle₁ : (gtOneDivisors n).card ≤ (gtOneDivisors m).card :=
    Finset.card_le_card_of_injOn (nextDivisor m)
      (fun x hx ↦ (nextDivisor_mem_and_lt hm (hDn_lt_m x hx)).1)
      (injOn_nextDivisor h.symm hm Finset.Subset.rfl hDn_lt_m)
  have hDm_lt_n : ∀ y ∈ (gtOneDivisors m).erase m, y < n :=
    fun _ hy ↦ lt_other_of_mem_erase_self h hy
  have hle₂_erase : ((gtOneDivisors m).erase m).card ≤
      ((gtOneDivisors n).erase n.minFac).card :=
    Finset.card_le_card_of_injOn (nextDivisor n)
      (fun y hy ↦ nextDivisor_mem_erase_minFac hn hmin (Finset.erase_subset m _ hy)
        (hDm_lt_n y hy))
      (injOn_nextDivisor h hn (Finset.erase_subset m _) hDm_lt_n)
  have hm_card : ((gtOneDivisors m).erase m).card + 1 = (gtOneDivisors m).card :=
    Finset.card_erase_add_one (self_mem_gtOneDivisors hm)
  have hn_card : ((gtOneDivisors n).erase n.minFac).card + 1 = (gtOneDivisors n).card :=
    Finset.card_erase_add_one (minFac_mem_gtOneDivisors hn)
  omega

/-- If `(m, n)` is an interlocking pair with `1 < n`, `n.minFac < m.minFac`, and `m < n`,
then `m.divisors.card + 1 = n.divisors.card`. -/
theorem AreInterlocking.card_divisors_add_one_eq_of_gt {m n : ℕ} (hn : 1 < n)
    (h : AreInterlocking m n) (hmin : n.minFac < m.minFac) (hmn : m < n) :
    m.divisors.card + 1 = n.divisors.card := by
  have hm : 1 < m := one_lt_left_of_minFac_lt h hn hmin
  rw [card_divisors_eq_card_gtOneDivisors_add_one h.pos_left,
    card_divisors_eq_card_gtOneDivisors_add_one h.pos_right]
  have hDm_lt_n : ∀ y ∈ gtOneDivisors m, y < n := fun y hy ↦ by
    have hy_le : y ≤ m :=
      Nat.le_of_dvd h.pos_left (Nat.mem_divisors.mp (mem_gtOneDivisors_iff.mp hy).1).1
    exact lt_of_le_of_lt hy_le hmn
  have hle₁ : (gtOneDivisors m).card ≤ ((gtOneDivisors n).erase n.minFac).card :=
    Finset.card_le_card_of_injOn (nextDivisor n)
      (fun y hy ↦ nextDivisor_mem_erase_minFac hn hmin hy (hDm_lt_n y hy))
      (injOn_nextDivisor h hn Finset.Subset.rfl hDm_lt_n)
  have hDn_lt_m : ∀ x ∈ (gtOneDivisors n).erase n, x < m :=
    fun _ hx ↦ lt_other_of_mem_erase_self h.symm hx
  have hle₂ : ((gtOneDivisors n).erase n).card ≤ (gtOneDivisors m).card :=
    Finset.card_le_card_of_injOn (nextDivisor m)
      (fun x hx ↦ (nextDivisor_mem_and_lt hm (hDn_lt_m x hx)).1)
      (injOn_nextDivisor h.symm hm (Finset.erase_subset n _) hDn_lt_m)
  have hn_min : ((gtOneDivisors n).erase n.minFac).card + 1 = (gtOneDivisors n).card :=
    Finset.card_erase_add_one (minFac_mem_gtOneDivisors hn)
  have hn_self : ((gtOneDivisors n).erase n).card + 1 = (gtOneDivisors n).card :=
    Finset.card_erase_add_one (self_mem_gtOneDivisors hn)
  omega

/-- If `(m, n)` is an interlocking pair with `1 < n`, `n.minFac < m.minFac`, and `m < n`,
then `m.divisors.card = n.divisors.card - 1`. -/
theorem AreInterlocking.card_divisors_eq_pred_of_gt {m n : ℕ} (hn : 1 < n)
    (h : AreInterlocking m n) (hmin : n.minFac < m.minFac) (hmn : m < n) :
    m.divisors.card = n.divisors.card - 1 := by
  have hadd := h.card_divisors_add_one_eq_of_gt hn hmin hmn
  omega

/-- For an interlocking pair `(m, n)` with `1 < n` and `n.minFac < m.minFac`,
`m.divisors.card = n.divisors.card` when `n < m` and `m.divisors.card = n.divisors.card - 1`
when `m < n`. -/
theorem AreInterlocking.card_divisors_of_minFac_lt {m n : ℕ} (hn : 1 < n)
    (h : AreInterlocking m n) (hmin : n.minFac < m.minFac) :
    (n < m → m.divisors.card = n.divisors.card) ∧
      (m < n → m.divisors.card = n.divisors.card - 1) :=
  ⟨h.card_divisors_eq_of_lt hn hmin, h.card_divisors_eq_pred_of_gt hn hmin⟩

/-- For an interlocking pair `(m, n)` with `1 < n` and `n.minFac < m.minFac`, either
`m.divisors.card = n.divisors.card` or `m.divisors.card + 1 = n.divisors.card`. -/
theorem AreInterlocking.card_divisors_mem_pair_of_minFac_lt {m n : ℕ} (hn : 1 < n)
    (h : AreInterlocking m n) (hmin : n.minFac < m.minFac) :
    m.divisors.card = n.divisors.card ∨ m.divisors.card + 1 = n.divisors.card := by
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · exact Or.inl (h.card_divisors_eq_of_lt hn hmin hnm)
  · exact False.elim (Nat.lt_irrefl _ hmin)
  · exact Or.inr (h.card_divisors_add_one_eq_of_gt hn hmin hmn)

/-- Non-vacuity witness for the `n < m` case of Lemma 1: `(21, 10)` interlocks with
`10.minFac = 2 < 3 = 21.minFac` and `10 < 21`. -/
theorem areInterlocking_21_10 : AreInterlocking 21 10 := by decide

end Papers.arxiv_2510_19727
