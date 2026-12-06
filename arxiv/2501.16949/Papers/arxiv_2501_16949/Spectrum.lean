module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Non-Uniform Spectrum $\Lambda = \{0, r/N\} + 2\mathbb{Z}$ and Finite Window $[2K]$

Structural theory of the non-uniform index set $\Lambda = \{0, r / N\} + 2\mathbb{Z}$ and the
finite iteration window $[2K]$ used throughout non-uniform dynamical sampling:

1. Admissibility predicate `IsNonuniformParam N r` (`1 ≤ N`, `Odd r`, `Nat.Coprime r N`,
   `1 ≤ r ≤ 2N - 1`) with concrete witnesses `(1, 1)` and `(2, 3)`.
2. Spectrum set `nonuniformSet N r : Set ℝ` and subtype `NonuniformIdx N r`, canonical branch
   maps `evenPt` and `shiftedPt`, disjointness `evenPt_ne_shiftedPt`, countability, and
   infinitude.
3. Bi-ray enumeration (`posRay`, `negRay`), injectivity, disjointness, covering, and equivalence
   `comap_abs_eq_cofinite` identifying $|\lambda| \to \infty$ with `Filter.cofinite`.
4. Finite iteration window `finWindow N r K` of cardinality `4 * K` representing `[2K]`.

## Main declarations

- `Papers.arxiv_2501_16949.IsNonuniformParam`, `Papers.arxiv_2501_16949.nonuniformSet`,
  `Papers.arxiv_2501_16949.NonuniformIdx`, `Papers.arxiv_2501_16949.evenPt`,
  `Papers.arxiv_2501_16949.shiftedPt`, `Papers.arxiv_2501_16949.evenPt_ne_shiftedPt`,
  `Papers.arxiv_2501_16949.posRay`, `Papers.arxiv_2501_16949.negRay`,
  `Papers.arxiv_2501_16949.comap_abs_eq_cofinite`, `Papers.arxiv_2501_16949.finWindow`,
  `Papers.arxiv_2501_16949.card_finWindow`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`):

- Section 2.2 (ll. 132–146): `IsNonuniformParam`, `nonuniformSet`, `NonuniformIdx`.
- Definition 2.4 (ll. 143–145, non-uniform frame): `InnerProductSpace.IsHilbertFrame` over
  `NonuniformIdx N r`.
- Section 3 (ll. 148–153): finite window `[2K]` (`finWindow` of cardinality
  `4 * K` for `K ≥ 1`).

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set

namespace Papers.arxiv_2501_16949

/-- Admissibility parameters `(N, r)` for the non-uniform spectrum `Λ = {0, r / N} + 2ℤ`:
`1 ≤ N`, `Odd r`, `Nat.Coprime r N`, and `1 ≤ r ≤ 2 * N - 1`. -/
@[expose, nolint defsWithUnderscore] def IsNonuniformParam (N r : ℕ) : Prop :=
  1 ≤ N ∧ Odd r ∧ Nat.Coprime r N ∧ 1 ≤ r ∧ r ≤ 2 * N - 1

/-- Definitional equation for `IsNonuniformParam`. -/
theorem isNonuniformParam_def (N r : ℕ) :
    IsNonuniformParam N r = (1 ≤ N ∧ Odd r ∧ Nat.Coprime r N ∧ 1 ≤ r ∧ r ≤ 2 * N - 1) := rfl

/-- Characterization of `IsNonuniformParam`. -/
@[grind =] theorem isNonuniformParam_iff {N r : ℕ} :
    IsNonuniformParam N r ↔ 1 ≤ N ∧ Odd r ∧ Nat.Coprime r N ∧ 1 ≤ r ∧ r ≤ 2 * N - 1 := Iff.rfl

section ParamProjections

variable {N r : ℕ}

/-- Lower bound `1 ≤ N` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.one_le_N (h : IsNonuniformParam N r) : 1 ≤ N := h.1
/-- Oddness of `r` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.odd_r (h : IsNonuniformParam N r) : Odd r := h.2.1
/-- Coprimality `Nat.Coprime r N` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.coprime (h : IsNonuniformParam N r) : Nat.Coprime r N := h.2.2.1
/-- Lower bound `1 ≤ r` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.one_le_r (h : IsNonuniformParam N r) : 1 ≤ r := h.2.2.2.1
/-- Upper bound `r ≤ 2 * N - 1` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.r_le (h : IsNonuniformParam N r) : r ≤ 2 * N - 1 := h.2.2.2.2

/-- Strict positivity `0 < (r : ℝ) / (N : ℝ)` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.r_div_N_pos (h : IsNonuniformParam N r) :
    (0 : ℝ) < (r : ℝ) / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_N
  have hr : (0 : ℝ) < r := by exact_mod_cast h.one_le_r
  exact div_pos hr hN

/-- Strict upper bound `(r : ℝ) / (N : ℝ) < 2` from `IsNonuniformParam N r`. -/
theorem IsNonuniformParam.r_div_N_lt_two (h : IsNonuniformParam N r) :
    (r : ℝ) / (N : ℝ) < 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_N
  have hN1 : 1 ≤ N := h.one_le_N
  have hr_nat : r < 2 * N := lt_of_le_of_lt h.r_le (Nat.sub_lt (by omega) one_pos)
  have hr : (r : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hr_nat
  exact (div_lt_iff₀ hN).mpr hr

end ParamProjections

/-- Concrete parameter witness `(N, r) = (1, 1)` (the standard integer lattice `ℤ`). -/
theorem isNonuniformParam_one_one : IsNonuniformParam 1 1 := by
  refine ⟨le_rfl, ⟨0, rfl⟩, Nat.coprime_one_left 1, le_rfl, by omega⟩

/-- Concrete parameter witness `(N, r) = (2, 3)` (`Λ = {0, 3/2} + 2ℤ`). -/
theorem isNonuniformParam_two_three : IsNonuniformParam 2 3 := by
  refine ⟨by omega, ⟨1, rfl⟩, by decide, by omega, by omega⟩

/-- The non-uniform spectrum `Λ = {0, r / N} + 2ℤ` as a subset of `ℝ`. -/
@[expose, nolint defsWithUnderscore] def nonuniformSet (N r : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, x = 2 * (k : ℝ) ∨ x = 2 * (k : ℝ) + (r : ℝ) / (N : ℝ)}

/-- Definitional equation for `nonuniformSet`. -/
theorem nonuniformSet_def (N r : ℕ) :
    nonuniformSet N r =
      {x : ℝ | ∃ k : ℤ, x = 2 * (k : ℝ) ∨ x = 2 * (k : ℝ) + (r : ℝ) / (N : ℝ)} := rfl

/-- Membership characterization for `nonuniformSet`. -/
@[simp, grind =] theorem mem_nonuniformSet_iff {N r : ℕ} {x : ℝ} :
    x ∈ nonuniformSet N r ↔
      ∃ k : ℤ, x = 2 * (k : ℝ) ∨ x = 2 * (k : ℝ) + (r : ℝ) / (N : ℝ) := Iff.rfl

/-- Index subtype for elements of the non-uniform spectrum `nonuniformSet N r`. -/
@[nolint defsWithUnderscore]
abbrev NonuniformIdx (N r : ℕ) := ↥(nonuniformSet N r)

/-- Even-branch point `2 * k` in `NonuniformIdx N r`. -/
@[expose, nolint defsWithUnderscore] def evenPt (N r : ℕ) (k : ℤ) : NonuniformIdx N r :=
  ⟨2 * (k : ℝ), ⟨k, Or.inl rfl⟩⟩

/-- Definitional equation for `evenPt`. -/
theorem evenPt_def (N r : ℕ) (k : ℤ) :
    evenPt N r k = ⟨2 * (k : ℝ), ⟨k, Or.inl rfl⟩⟩ := rfl

/-- Real value of `evenPt N r k`. -/
@[simp, grind =] theorem coe_evenPt (N r : ℕ) (k : ℤ) :
    ((evenPt N r k : NonuniformIdx N r) : ℝ) = 2 * (k : ℝ) := rfl

/-- Shifted-branch point `2 * k + r / N` in `NonuniformIdx N r`. -/
@[expose, nolint defsWithUnderscore] def shiftedPt (N r : ℕ) (k : ℤ) : NonuniformIdx N r :=
  ⟨2 * (k : ℝ) + (r : ℝ) / (N : ℝ), ⟨k, Or.inr rfl⟩⟩

/-- Definitional equation for `shiftedPt`. -/
theorem shiftedPt_def (N r : ℕ) (k : ℤ) :
    shiftedPt N r k = ⟨2 * (k : ℝ) + (r : ℝ) / (N : ℝ), ⟨k, Or.inr rfl⟩⟩ := rfl

/-- Real value of `shiftedPt N r k`. -/
@[simp, grind =] theorem coe_shiftedPt (N r : ℕ) (k : ℤ) :
    ((shiftedPt N r k : NonuniformIdx N r) : ℝ) = 2 * (k : ℝ) + (r : ℝ) / (N : ℝ) := rfl

/-- Injectivity of `evenPt N r : ℤ → NonuniformIdx N r`. -/
theorem evenPt_injective (N r : ℕ) : Function.Injective (evenPt N r) := by
  intro k₁ k₂ h
  have hval := congrArg Subtype.val h
  simp only [coe_evenPt] at hval
  have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
  exact Int.cast_injective hk

/-- Equivalence `evenPt N r k₁ = evenPt N r k₂ ↔ k₁ = k₂`. -/
@[simp] theorem evenPt_inj {N r : ℕ} {k₁ k₂ : ℤ} :
    evenPt N r k₁ = evenPt N r k₂ ↔ k₁ = k₂ := (evenPt_injective N r).eq_iff

/-- Injectivity of `shiftedPt N r : ℤ → NonuniformIdx N r`. -/
theorem shiftedPt_injective (N r : ℕ) : Function.Injective (shiftedPt N r) := by
  intro k₁ k₂ h
  have hval := congrArg Subtype.val h
  simp only [coe_shiftedPt] at hval
  have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
  exact Int.cast_injective hk

/-- Equivalence `shiftedPt N r k₁ = shiftedPt N r k₂ ↔ k₁ = k₂`. -/
@[simp] theorem shiftedPt_inj {N r : ℕ} {k₁ k₂ : ℤ} :
    shiftedPt N r k₁ = shiftedPt N r k₂ ↔ k₁ = k₂ := (shiftedPt_injective N r).eq_iff

/-- Under `IsNonuniformParam N r`, the even and shifted branches of `nonuniformSet N r` are
pairwise disjoint. -/
theorem evenPt_ne_shiftedPt {N r : ℕ} (h : IsNonuniformParam N r) (k₁ k₂ : ℤ) :
    evenPt N r k₁ ≠ shiftedPt N r k₂ := by
  intro heq
  have hval := congrArg Subtype.val heq
  simp only [coe_evenPt, coe_shiftedPt] at hval
  have hdiff : (r : ℝ) / (N : ℝ) = 2 * ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by linarith [h.r_div_N_pos]
  have hlt : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by linarith [h.r_div_N_lt_two]
  have hi1 : 0 < k₁ - k₂ := by exact_mod_cast hpos
  have hi2 : k₁ - k₂ < 1 := by exact_mod_cast hlt
  omega

/-- Under `IsNonuniformParam N r`, `shiftedPt N r k₁ ≠ evenPt N r k₂`. -/
theorem shiftedPt_ne_evenPt {N r : ℕ} (h : IsNonuniformParam N r) (k₁ k₂ : ℤ) :
    shiftedPt N r k₁ ≠ evenPt N r k₂ :=
  (evenPt_ne_shiftedPt h k₂ k₁).symm

/-- Every element of `NonuniformIdx N r` lies in the even or shifted branch. -/
theorem exists_evenPt_or_shiftedPt {N r : ℕ} (x : NonuniformIdx N r) :
    (∃ k : ℤ, evenPt N r k = x) ∨ (∃ k : ℤ, shiftedPt N r k = x) := by
  obtain ⟨k, hk | hk⟩ := mem_nonuniformSet_iff.mp x.2
  · exact Or.inl ⟨k, Subtype.ext (by simp [hk])⟩
  · exact Or.inr ⟨k, Subtype.ext (by simp [hk])⟩

/-- Countability of `NonuniformIdx N r`. -/
scoped instance instCountableNonuniformIdx (N r : ℕ) : Countable (NonuniformIdx N r) := by
  refine Function.Surjective.countable (f := Sum.elim (evenPt N r) (shiftedPt N r)) fun x ↦ ?_
  rcases exists_evenPt_or_shiftedPt x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨Sum.inl k, rfl⟩
  · exact ⟨Sum.inr k, rfl⟩

/-- Countability of `nonuniformSet N r` as a subset of `ℝ`. -/
theorem countable_nonuniformSet (N r : ℕ) : (nonuniformSet N r).Countable :=
  Set.countable_coe_iff.mp (instCountableNonuniformIdx N r)

/-- Infinitude of `NonuniformIdx N r`. -/
scoped instance instInfiniteNonuniformIdx (N r : ℕ) : Infinite (NonuniformIdx N r) :=
  Infinite.of_injective (evenPt N r) (evenPt_injective N r)

/-- Nonnegative ray enumeration `ℕ → NonuniformIdx N r` sending `2 * m ↦ evenPt m` and
`2 * m + 1 ↦ shiftedPt m`. -/
@[expose, nolint defsWithUnderscore] def posRay (N r : ℕ) (n : ℕ) : NonuniformIdx N r :=
  if n % 2 = 0 then evenPt N r ((n / 2 : ℕ) : ℤ) else shiftedPt N r ((n / 2 : ℕ) : ℤ)

/-- Definitional equation for `posRay`. -/
theorem posRay_def (N r n : ℕ) :
    posRay N r n =
      if n % 2 = 0 then evenPt N r ((n / 2 : ℕ) : ℤ) else shiftedPt N r ((n / 2 : ℕ) : ℤ) := rfl

/-- Evaluation of `posRay` on even indices `2 * m`. -/
@[simp, grind =] theorem posRay_two_mul (N r m : ℕ) :
    posRay N r (2 * m) = evenPt N r m := by
  simp [posRay_def]

/-- Evaluation of `posRay` on odd indices `2 * m + 1`. -/
@[simp, grind =] theorem posRay_two_mul_add_one (N r m : ℕ) :
    posRay N r (2 * m + 1) = shiftedPt N r m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [posRay_def, Nat.add_mod, hdiv]

/-- Negative ray enumeration `ℕ → NonuniformIdx N r` sending `2 * m ↦ evenPt (-(m + 1))` and
`2 * m + 1 ↦ shiftedPt (-(m + 1))`. -/
@[expose, nolint defsWithUnderscore] def negRay (N r : ℕ) (n : ℕ) : NonuniformIdx N r :=
  if n % 2 = 0 then evenPt N r (-((n / 2 : ℕ) + 1 : ℤ))
  else shiftedPt N r (-((n / 2 : ℕ) + 1 : ℤ))

/-- Definitional equation for `negRay`. -/
theorem negRay_def (N r n : ℕ) :
    negRay N r n =
      if n % 2 = 0 then evenPt N r (-((n / 2 : ℕ) + 1 : ℤ))
      else shiftedPt N r (-((n / 2 : ℕ) + 1 : ℤ)) := rfl

/-- Evaluation of `negRay` on even indices `2 * m`. -/
@[simp, grind =] theorem negRay_two_mul (N r m : ℕ) :
    negRay N r (2 * m) = evenPt N r (-((m : ℤ) + 1)) := by
  simp [negRay_def]

/-- Evaluation of `negRay` on odd indices `2 * m + 1`. -/
@[simp, grind =] theorem negRay_two_mul_add_one (N r m : ℕ) :
    negRay N r (2 * m + 1) = shiftedPt N r (-((m : ℤ) + 1)) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [negRay_def, Nat.add_mod, hdiv]

/-- Under `IsNonuniformParam N r`, `posRay N r` is injective. -/
theorem posRay_injective {N r : ℕ} (h : IsNonuniformParam N r) :
    Function.Injective (posRay N r) := by
  intro n₁ n₂ heq
  rcases Nat.even_or_odd' n₁ with ⟨m₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' n₂ with ⟨m₂, rfl | rfl⟩
  · simp only [posRay_two_mul, evenPt_inj, Nat.cast_inj] at heq; simp [heq]
  · simp only [posRay_two_mul, posRay_two_mul_add_one] at heq
    exact (evenPt_ne_shiftedPt h _ _ heq).elim
  · simp only [posRay_two_mul_add_one, posRay_two_mul] at heq
    exact (shiftedPt_ne_evenPt h _ _ heq).elim
  · simp only [posRay_two_mul_add_one, shiftedPt_inj, Nat.cast_inj] at heq; simp [heq]

/-- Under `IsNonuniformParam N r`, `negRay N r` is injective. -/
theorem negRay_injective {N r : ℕ} (h : IsNonuniformParam N r) :
    Function.Injective (negRay N r) := by
  intro n₁ n₂ heq
  rcases Nat.even_or_odd' n₁ with ⟨m₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' n₂ with ⟨m₂, rfl | rfl⟩
  · simp only [negRay_two_mul, evenPt_inj] at heq
    have hm : m₁ = m₂ := by omega
    simp [hm]
  · simp only [negRay_two_mul, negRay_two_mul_add_one] at heq
    exact (evenPt_ne_shiftedPt h _ _ heq).elim
  · simp only [negRay_two_mul_add_one, negRay_two_mul] at heq
    exact (shiftedPt_ne_evenPt h _ _ heq).elim
  · simp only [negRay_two_mul_add_one, shiftedPt_inj] at heq
    have hm : m₁ = m₂ := by omega
    simp [hm]

/-- Under `IsNonuniformParam N r`, the ranges of `posRay N r` and `negRay N r` are pointwise
disjoint. -/
theorem posRay_ne_negRay {N r : ℕ} (h : IsNonuniformParam N r) (n₁ n₂ : ℕ) :
    posRay N r n₁ ≠ negRay N r n₂ := by
  rcases Nat.even_or_odd' n₁ with ⟨m₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' n₂ with ⟨m₂, rfl | rfl⟩
  · simp only [posRay_two_mul, negRay_two_mul, ne_eq, evenPt_inj]; omega
  · simp only [posRay_two_mul, negRay_two_mul_add_one, ne_eq]; exact evenPt_ne_shiftedPt h _ _
  · simp only [posRay_two_mul_add_one, negRay_two_mul, ne_eq]; exact shiftedPt_ne_evenPt h _ _
  · simp only [posRay_two_mul_add_one, negRay_two_mul_add_one, ne_eq, shiftedPt_inj]; omega

/-- Disjointness of `Set.range (posRay N r)` and `Set.range (negRay N r)`. -/
theorem disjoint_range_posRay_negRay {N r : ℕ} (h : IsNonuniformParam N r) :
    Disjoint (Set.range (posRay N r)) (Set.range (negRay N r)) := by
  rw [Set.disjoint_left]
  rintro x ⟨n₁, rfl⟩ ⟨n₂, hn₂⟩
  exact posRay_ne_negRay h n₁ n₂ hn₂.symm

/-- Every element of `NonuniformIdx N r` lies in the range of `posRay N r` or `negRay N r`. -/
theorem exists_posRay_or_negRay {N r : ℕ} (x : NonuniformIdx N r) :
    (∃ n : ℕ, posRay N r n = x) ∨ (∃ n : ℕ, negRay N r n = x) := by
  rcases exists_evenPt_or_shiftedPt x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases hk : 0 ≤ k
    · refine Or.inl ⟨2 * k.toNat, ?_⟩
      simp [Int.toNat_of_nonneg hk]
    · refine Or.inr ⟨2 * (-k - 1).toNat, ?_⟩
      simp only [negRay_two_mul, evenPt_inj]
      omega
  · by_cases hk : 0 ≤ k
    · refine Or.inl ⟨2 * k.toNat + 1, ?_⟩
      simp [Int.toNat_of_nonneg hk]
    · refine Or.inr ⟨2 * (-k - 1).toNat + 1, ?_⟩
      simp only [negRay_two_mul_add_one, shiftedPt_inj]
      omega

/-- Covering identity `Set.range (posRay N r) ∪ Set.range (negRay N r) = Set.univ`. -/
theorem range_posRay_union_range_negRay (N r : ℕ) :
    Set.range (posRay N r) ∪ Set.range (negRay N r) = Set.univ := by
  ext x
  simpa using exists_posRay_or_negRay x

/-- Equivalence between `|λ| → ∞` along `NonuniformIdx N r` and the `cofinite` filter. -/
theorem comap_abs_eq_cofinite {N r : ℕ} (h : IsNonuniformParam N r) :
    Filter.comap (fun x : NonuniformIdx N r ↦ |(x : ℝ)|) Filter.atTop = Filter.cofinite := by
  classical
  refine le_antisymm ?_ ?_
  · intro s hs
    have hfin : sᶜ.Finite := Filter.mem_cofinite.mp hs
    refine Filter.mem_comap.mpr ?_
    by_cases hne : hfin.toFinset.Nonempty
    · let B : ℝ := hfin.toFinset.sup' hne (fun x ↦ |(x : ℝ)|) + 1
      refine ⟨Set.Ici B, Filter.mem_atTop B, fun x hx ↦ ?_⟩
      by_contra hns
      have hxF : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hns
      have hle : |(x : ℝ)| ≤ hfin.toFinset.sup' hne (fun y ↦ |(y : ℝ)|) :=
        Finset.le_sup' (fun y : NonuniformIdx N r ↦ |(y : ℝ)|) hxF
      have hge : B ≤ |(x : ℝ)| := hx
      linarith
    · refine ⟨Set.Ici 0, Filter.mem_atTop 0, fun x _ ↦ ?_⟩
      by_contra hns
      exact hne ⟨x, hfin.mem_toFinset.mpr hns⟩
  · intro s hs
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp hs
    obtain ⟨b, hb⟩ := Filter.mem_atTop_sets.mp ht
    have hsub_compl : sᶜ ⊆ {x : NonuniformIdx N r | |(x : ℝ)| < b} := fun x hx ↦ by
      by_contra hle
      exact hx (hsub (hb |(x : ℝ)| (not_lt.mp hle)))
    let M : ℤ := ⌈(|b| + 2) / 2⌉
    have hM : (|b| + 2) / 2 ≤ (M : ℝ) := Int.le_ceil ((|b| + 2) / 2)
    have hcov : {x : NonuniformIdx N r | |(x : ℝ)| < b} ⊆
        (evenPt N r '' (Set.Icc (-M) M : Set ℤ)) ∪
          (shiftedPt N r '' (Set.Icc (-M) M : Set ℤ)) := by
      intro x hx
      have hlt : |(x : ℝ)| < b := hx
      have hlt_abs : |(x : ℝ)| < |b| := lt_of_lt_of_le hlt (le_abs_self b)
      rcases exists_evenPt_or_shiftedPt x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine Or.inl ⟨k, ?_, rfl⟩
        rw [coe_evenPt, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hlt_abs
        have hk_le : |(k : ℝ)| ≤ (M : ℝ) := by linarith
        obtain ⟨hk1, hk2⟩ := abs_le.mp hk_le
        exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
      · refine Or.inr ⟨k, ?_, rfl⟩
        rw [coe_shiftedPt] at hlt_abs
        have htri := abs_sub_le (2 * (k : ℝ)) (2 * (k : ℝ) + (r : ℝ) / (N : ℝ)) 0
        simp only [sub_zero, sub_add_cancel_left, abs_neg] at htri
        have hrN_abs : |(r : ℝ) / (N : ℝ)| < 2 := by
          rw [abs_of_pos h.r_div_N_pos]; exact h.r_div_N_lt_two
        have h2k : |2 * (k : ℝ)| = 2 * |(k : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        have hk_le : |(k : ℝ)| ≤ (M : ℝ) := by linarith
        obtain ⟨hk1, hk2⟩ := abs_le.mp hk_le
        exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
    have hfin_box : ((evenPt N r '' (Set.Icc (-M) M : Set ℤ)) ∪
        (shiftedPt N r '' (Set.Icc (-M) M : Set ℤ))).Finite :=
      ((Set.finite_Icc (-M) M).image _).union ((Set.finite_Icc (-M) M).image _)
    exact Filter.mem_cofinite.mpr (hfin_box.subset (hsub_compl.trans hcov))

/-- Finite window `[2K]` of size `4 * K` in `NonuniformIdx N r`, formed by the first `2 * K`
elements of `posRay N r` and `negRay N r`. -/
@[expose, nolint defsWithUnderscore] def finWindow (N r K : ℕ) : Finset (NonuniformIdx N r) :=
  let _ := Classical.decEq (NonuniformIdx N r)
  (Finset.range (2 * K)).image (posRay N r) ∪ (Finset.range (2 * K)).image (negRay N r)

/-- Definitional equation for `finWindow`. -/
theorem finWindow_def (N r K : ℕ) :
    finWindow N r K =
      let _ := Classical.decEq (NonuniformIdx N r)
      (Finset.range (2 * K)).image (posRay N r) ∪ (Finset.range (2 * K)).image (negRay N r) :=
  rfl

/-- Membership characterization for `finWindow`. -/
@[simp, grind =] theorem mem_finWindow_iff {N r K : ℕ} {x : NonuniformIdx N r} :
    x ∈ finWindow N r K ↔
      (∃ n < 2 * K, posRay N r n = x) ∨ (∃ n < 2 * K, negRay N r n = x) := by
  rw [finWindow_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]

/-- Under `IsNonuniformParam N r`, the finite window `finWindow N r K` has cardinality `4 * K`. -/
theorem card_finWindow {N r : ℕ} (h : IsNonuniformParam N r) (K : ℕ) :
    (finWindow N r K).card = 4 * K := by
  let _ := Classical.decEq (NonuniformIdx N r)
  rw [finWindow_def, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (posRay_injective h),
    Finset.card_image_of_injective _ (negRay_injective h), Finset.card_range]
  · ring
  · rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨n₂, _, hn2⟩ := Finset.mem_image.mp hx2
    exact posRay_ne_negRay h n₁ n₂ hn2.symm

/-- For `1 ≤ K`, `evenPt N r 0` (`0`) belongs to `finWindow N r K`. -/
theorem evenPt_zero_mem_finWindow {N r K : ℕ} (hK : 1 ≤ K) :
    evenPt N r 0 ∈ finWindow N r K :=
  mem_finWindow_iff.mpr (Or.inl ⟨0, by omega, by simpa using posRay_two_mul N r 0⟩)

/-- For `1 ≤ K`, `shiftedPt N r 0` (`r / N`) belongs to `finWindow N r K`. -/
theorem shiftedPt_zero_mem_finWindow {N r K : ℕ} (hK : 1 ≤ K) :
    shiftedPt N r 0 ∈ finWindow N r K :=
  mem_finWindow_iff.mpr (Or.inl ⟨1, by omega, by simpa using posRay_two_mul_add_one N r 0⟩)

/-- For `1 ≤ K`, `evenPt N r (-1)` (`-2`) belongs to `finWindow N r K`. -/
theorem evenPt_neg_one_mem_finWindow {N r K : ℕ} (hK : 1 ≤ K) :
    evenPt N r (-1) ∈ finWindow N r K :=
  mem_finWindow_iff.mpr (Or.inr ⟨0, by omega, by simpa using negRay_two_mul N r 0⟩)

/-- For `1 ≤ K`, `shiftedPt N r (-1)` (`-2 + r / N`) belongs to `finWindow N r K`. -/
theorem shiftedPt_neg_one_mem_finWindow {N r K : ℕ} (hK : 1 ≤ K) :
    shiftedPt N r (-1) ∈ finWindow N r K :=
  mem_finWindow_iff.mpr (Or.inr ⟨1, by omega, by simpa using negRay_two_mul_add_one N r 0⟩)

end Papers.arxiv_2501_16949
