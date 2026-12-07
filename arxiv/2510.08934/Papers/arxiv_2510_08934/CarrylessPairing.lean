module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Rosko, "On the Golden Ratio and
   Stable Self-Application", arXiv:2510.08934 (v3), https://arxiv.org/abs/2510.08934v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Primrec.Arithmetic
public import Mathlib.Data.Nat.Bitwise
public import TauCeti.Computability.Primrec.Bitwise
public import TauCeti.Data.Nat.BitIndices

import Mathlib.Tactic.Ring

/-!
# Carryless Binary Pairing and the Syntactic Pair Predicate

Formalization of Section 2.3, Section 2.5, and the pairing-decoding portion of Section 4.1 of
Milan Rosko, *On the Golden Ratio and Stable
Self-Application* (`arXiv:2510.08934v3`).

## Main declarations

- `Papers.arxiv_2510_08934.carrylessPair`: binary bit-interleaving pairing `π_CL(a, b)` placing
  the bits of `a` at even positions `2 * i` and the bits of `b` at odd positions `2 * i + 1`.
- `Papers.arxiv_2510_08934.evenBits`, `Papers.arxiv_2510_08934.oddBits`: even-position and
  odd-position binary projections `even(c)` and `odd(c)`.
- `Papers.arxiv_2510_08934.CarrylessPairPred`: syntactic pair predicate `Pair(c, a, b)` defined
  by `evenBits c = a ∧ oddBits c = b`.
- `Papers.arxiv_2510_08934.evenBits_carrylessPair`,
  `Papers.arxiv_2510_08934.oddBits_carrylessPair`,
  `Papers.arxiv_2510_08934.carrylessPair_evenBits_oddBits`,
  `Papers.arxiv_2510_08934.carrylessPair_injective`,
  `Papers.arxiv_2510_08934.carrylessEquiv`: round-trip inversion, injectivity, and explicit
  bijection `ℕ × ℕ ≃ ℕ`.
- `Papers.arxiv_2510_08934.carrylessPairPred_iff_eq`: equivalence
  `Pair(c, a, b) ↔ c = π_CL(a, b)`.
- `Papers.arxiv_2510_08934.primrec₂_carrylessPair`,
  `Papers.arxiv_2510_08934.primrec_evenBits`,
  `Papers.arxiv_2510_08934.primrec_oddBits`,
  `Papers.arxiv_2510_08934.primrec_carrylessPairPred`: primitive recursiveness of `π_CL`,
  `even`, `odd`, and `Pair`.

## Source correspondence

- `content.tex`: Definition `Carryless pairing` and
  injectivity remark.
- `content.tex`: Definition `Pair predicate`.
- `content.tex`: primitive recursiveness of pair decoding.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_08934

/-! ### Carryless Pairing and Binary Projections -/

/-- Carryless binary pairing `π_CL(a, b)`, placing the binary digits of `a` at even positions
`2 * i` and the binary digits of `b` at odd positions `2 * i + 1`. -/
@[nolint defsWithUnderscore]
def carrylessPair (a b : ℕ) : ℕ :=
  (∑ i ∈ Finset.range a, if a.testBit i then 2 ^ (2 * i) else 0) +
    (∑ i ∈ Finset.range b, if b.testBit i then 2 ^ (2 * i + 1) else 0)

/-- Definitional unfolding of `carrylessPair`. -/
theorem carrylessPair_def (a b : ℕ) :
    carrylessPair a b =
      (∑ i ∈ Finset.range a, if a.testBit i then 2 ^ (2 * i) else 0) +
        (∑ i ∈ Finset.range b, if b.testBit i then 2 ^ (2 * i + 1) else 0) := by
  rfl

/-- Projection `even(c)` extracting the even binary positions of `c`. -/
@[nolint defsWithUnderscore]
def evenBits (c : ℕ) : ℕ :=
  ∑ i ∈ Finset.range c, if c.testBit (2 * i) then 2 ^ i else 0

/-- Definitional unfolding of `evenBits`. -/
theorem evenBits_def (c : ℕ) :
    evenBits c = ∑ i ∈ Finset.range c, if c.testBit (2 * i) then 2 ^ i else 0 := by
  rfl

/-- Projection `odd(c)` extracting the odd binary positions of `c`. -/
@[nolint defsWithUnderscore]
def oddBits (c : ℕ) : ℕ :=
  ∑ i ∈ Finset.range c, if c.testBit (2 * i + 1) then 2 ^ i else 0

/-- Definitional unfolding of `oddBits`. -/
theorem oddBits_def (c : ℕ) :
    oddBits c = ∑ i ∈ Finset.range c, if c.testBit (2 * i + 1) then 2 ^ i else 0 := by
  rfl

private lemma testBit_false_of_le (n i : ℕ) (hi : n ≤ i) : n.testBit i = false :=
  Nat.testBit_eq_false_of_lt (hi.trans_lt i.lt_two_pow_self)

private lemma sum_range_ite_pow_eq_sum_filter {n : ℕ} (p : ℕ → Bool) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, if p i then 2 ^ f i else 0) =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ p i = true), 2 ^ f i := by
  rw [Finset.sum_filter]

private lemma sum_range_testBit_eq_sum_two_pow {a m : ℕ} (hm : ∀ i, a.testBit i = true → i < m)
    (f : ℕ → ℕ) (hf : Function.Injective f) :
    (∑ i ∈ Finset.range m, if a.testBit i then 2 ^ f i else 0) =
      ∑ j ∈ (Finset.equivBitIndices a).image f, 2 ^ j := by
  rw [sum_range_ite_pow_eq_sum_filter, Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.equivBitIndices_apply,
    List.mem_toFinset, Nat.mem_bitIndices]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm i h, h⟩⟩

/-- Truncating the binary-expansion sum at any upper bounds `a < 2 ^ k` and `b < 2 ^ l` yields the
exact `carrylessPair a b`. -/
theorem carrylessPair_eq_sum_of_lt_two_pow {a b k l : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ l) :
    carrylessPair a b =
      (∑ i ∈ Finset.range k, (if a.testBit i then 1 else 0) * 2 ^ (2 * i)) +
        (∑ i ∈ Finset.range l, (if b.testBit i then 1 else 0) * 2 ^ (2 * i + 1)) := by
  have ha' : ∀ i, a.testBit i = true → i < k := fun i hi ↦ by
    by_contra! hle
    have hlt : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by omega) hle)
    simp [Nat.testBit_eq_false_of_lt hlt] at hi
  have hb' : ∀ i, b.testBit i = true → i < l := fun i hi ↦ by
    by_contra! hle
    have hlt : b < 2 ^ i := hb.trans_le (Nat.pow_le_pow_right (by omega) hle)
    simp [Nat.testBit_eq_false_of_lt hlt] at hi
  have ha0 : ∀ i, a.testBit i = true → i < a := fun i hi ↦ by
    by_contra! hle
    simp [testBit_false_of_le a i hle] at hi
  have hb0 : ∀ i, b.testBit i = true → i < b := fun i hi ↦ by
    by_contra! hle
    simp [testBit_false_of_le b i hle] at hi
  have h1 := sum_range_testBit_eq_sum_two_pow ha0 (fun i ↦ 2 * i)
    (fun x y (h : 2 * x = 2 * y) ↦ by omega)
  have h2 := sum_range_testBit_eq_sum_two_pow ha' (fun i ↦ 2 * i)
    (fun x y (h : 2 * x = 2 * y) ↦ by omega)
  have h3 := sum_range_testBit_eq_sum_two_pow hb0 (fun i ↦ 2 * i + 1)
    (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)
  have h4 := sum_range_testBit_eq_sum_two_pow hb' (fun i ↦ 2 * i + 1)
    (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)
  rw [carrylessPair_def, h1, ← h2, h3, ← h4]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases a.testBit i <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases b.testBit i <;> simp

private lemma carrylessPair_eq_sum_bitIndices (a b : ℕ) :
    carrylessPair a b =
      ∑ j ∈ ((Finset.equivBitIndices a).image (2 * ·) ∪
        (Finset.equivBitIndices b).image (2 * · + 1)), 2 ^ j := by
  have ha0 : ∀ i, a.testBit i = true → i < a := fun i hi ↦ by
    by_contra! hle; simp [testBit_false_of_le a i hle] at hi
  have hb0 : ∀ i, b.testBit i = true → i < b := fun i hi ↦ by
    by_contra! hle; simp [testBit_false_of_le b i hle] at hi
  have hdisj : Disjoint ((Finset.equivBitIndices a).image (2 * ·))
      ((Finset.equivBitIndices b).image (2 * · + 1)) := by
    rw [Finset.disjoint_left]
    rintro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨k, _, hk⟩
    omega
  rw [carrylessPair_def,
    sum_range_testBit_eq_sum_two_pow ha0 (2 * ·) (fun x y (h : 2 * x = 2 * y) ↦ by omega),
    sum_range_testBit_eq_sum_two_pow hb0 (2 * · + 1)
      (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega),
    Finset.sum_union hdisj]

/-- Even binary digits of `carrylessPair a b` recover `a`. -/
@[simp]
theorem testBit_carrylessPair_two_mul (a b i : ℕ) :
    (carrylessPair a b).testBit (2 * i) = a.testBit i := by
  rw [carrylessPair_eq_sum_bitIndices, Nat.testBit_sum_two_pow, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, _, h⟩)
    · have : k = i := by omega
      subst this; exact hk
    · omega
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

/-- Odd binary digits of `carrylessPair a b` recover `b`. -/
@[simp]
theorem testBit_carrylessPair_two_mul_add_one (a b i : ℕ) :
    (carrylessPair a b).testBit (2 * i + 1) = b.testBit i := by
  rw [carrylessPair_eq_sum_bitIndices, Nat.testBit_sum_two_pow, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices]
  constructor
  · rintro (⟨k, _, h⟩ | ⟨k, hk, h⟩)
    · omega
    · have : k = i := by omega
      subst this; exact hk
  · intro hi
    exact Or.inr ⟨i, hi, rfl⟩

/-- Base value `carrylessPair 0 0 = 0`. -/
@[simp]
theorem carrylessPair_zero_zero : carrylessPair 0 0 = 0 := by simp [carrylessPair_def]

/-- Binary digits of `evenBits c` equal `c.testBit (2 * i)`. -/
@[simp]
theorem testBit_evenBits (c i : ℕ) : (evenBits c).testBit i = c.testBit (2 * i) := by
  rw [evenBits_def, sum_range_ite_pow_eq_sum_filter, Nat.testBit_sum_two_pow, Bool.eq_iff_iff,
    decide_eq_true_iff, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra! hle
    have hle2 : c ≤ 2 * i := by omega
    simp [testBit_false_of_le c (2 * i) hle2] at h

/-- Binary digits of `oddBits c` equal `c.testBit (2 * i + 1)`. -/
@[simp]
theorem testBit_oddBits (c i : ℕ) : (oddBits c).testBit i = c.testBit (2 * i + 1) := by
  rw [oddBits_def, sum_range_ite_pow_eq_sum_filter, Nat.testBit_sum_two_pow, Bool.eq_iff_iff,
    decide_eq_true_iff, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra! hle
    have hle2 : c ≤ 2 * i + 1 := by omega
    simp [testBit_false_of_le c (2 * i + 1) hle2] at h

/-- `evenBits (carrylessPair a b) = a`. -/
@[simp]
theorem evenBits_carrylessPair (a b : ℕ) : evenBits (carrylessPair a b) = a :=
  Nat.eq_of_testBit_eq fun i ↦ by simp

/-- `oddBits (carrylessPair a b) = b`. -/
@[simp]
theorem oddBits_carrylessPair (a b : ℕ) : oddBits (carrylessPair a b) = b :=
  Nat.eq_of_testBit_eq fun i ↦ by simp

/-- `carrylessPair (evenBits c) (oddBits c) = c`. -/
@[simp]
theorem carrylessPair_evenBits_oddBits (c : ℕ) : carrylessPair (evenBits c) (oddBits c) = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · simp
  · simp

/-- Base value `evenBits 0 = 0`. -/
@[simp]
theorem evenBits_zero : evenBits 0 = 0 := by simp [evenBits_def]

/-- Base value `oddBits 0 = 0`. -/
@[simp]
theorem oddBits_zero : oddBits 0 = 0 := by simp [oddBits_def]

/-- Evaluation at `carrylessPair 1 0 = 1`. -/
@[simp]
theorem carrylessPair_one_zero : carrylessPair 1 0 = 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [testBit_carrylessPair_two_mul]
    cases i with
    | zero => simp
    | succ k =>
      have h1 : (1 : ℕ) < 2 ^ (k + 1) :=
        lt_of_lt_of_le (by decide : (1 : ℕ) < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (1 : ℕ) < 2 ^ (2 * (k + 1)) :=
        lt_of_lt_of_le (by decide : (1 : ℕ) < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
  · rw [testBit_carrylessPair_two_mul_add_one]
    have h2 : (1 : ℕ) < 2 ^ (2 * i + 1) :=
      lt_of_lt_of_le (by decide : (1 : ℕ) < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt h2]

/-- `carrylessPair` is injective as a binary pairing function. -/
theorem carrylessPair_injective : Function.Injective (Function.uncurry carrylessPair) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : a₁ = a₂ := by
    have := congrArg evenBits h
    simpa using this
  have hb : b₁ = b₂ := by
    have := congrArg oddBits h
    simpa using this
  simp [ha, hb]

/-- `carrylessPair` equality characterizes componentwise equality. -/
@[simp]
theorem carrylessPair_inj {a₁ b₁ a₂ b₂ : ℕ} :
    carrylessPair a₁ b₁ = carrylessPair a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@carrylessPair_injective (a₁, b₁) (a₂, b₂) h),
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Explicit bijection `ℕ × ℕ ≃ ℕ` induced by carryless pairing and even/odd projections. -/
@[nolint defsWithUnderscore]
def carrylessEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := carrylessPair p.1 p.2
  invFun c := (evenBits c, oddBits c)
  left_inv p := by simp
  right_inv c := by simp

/-- Forward evaluation of `carrylessEquiv`. -/
@[simp]
theorem carrylessEquiv_apply (p : ℕ × ℕ) : carrylessEquiv p = carrylessPair p.1 p.2 := by rfl

/-- Inverse evaluation of `carrylessEquiv`. -/
@[simp]
theorem carrylessEquiv_symm_apply (c : ℕ) : carrylessEquiv.symm c = (evenBits c, oddBits c) := by
  rfl

/-! ### Size and Subcode Bounds -/

/-- Every set bit of `a` at index `i` contributes `2 ^ (2 * i) ≥ 2 ^ i`, so `a ≤ carrylessPair a b`.
-/
theorem left_le_carrylessPair (a b : ℕ) : a ≤ carrylessPair a b := by
  have h1 : a = ∑ i ∈ Finset.equivBitIndices a, 2 ^ i := by
    rw [Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow]
  have h2 : ∑ i ∈ Finset.equivBitIndices a, 2 ^ i ≤
      ∑ i ∈ Finset.equivBitIndices a, 2 ^ (2 * i) :=
    Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : ∑ i ∈ Finset.equivBitIndices a, 2 ^ (2 * i) =
      ∑ j ∈ (Finset.equivBitIndices a).image (2 * ·), 2 ^ j :=
    (Finset.sum_image fun _ _ _ _ (h : 2 * _ = 2 * _) ↦ by omega).symm
  have h4 : ∑ j ∈ (Finset.equivBitIndices a).image (2 * ·), 2 ^ j ≤ carrylessPair a b := by
    rw [carrylessPair_eq_sum_bitIndices]
    exact Finset.sum_le_sum_of_subset (Finset.subset_union_left)
  omega

/-- Every set bit of `b` at index `i` contributes `2 ^ (2 * i + 1) ≥ 2 * 2 ^ i`, so
`2 * b ≤ carrylessPair a b`. -/
theorem two_mul_right_le_carrylessPair (a b : ℕ) : 2 * b ≤ carrylessPair a b := by
  have h1 : 2 * b = ∑ i ∈ Finset.equivBitIndices b, 2 ^ (i + 1) := by
    have hb : ∑ i ∈ Finset.equivBitIndices b, 2 ^ i = b := by
      rw [Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow]
    calc
      2 * b = 2 * ∑ i ∈ Finset.equivBitIndices b, 2 ^ i := by rw [hb]
      _ = ∑ i ∈ Finset.equivBitIndices b, 2 * 2 ^ i := Finset.mul_sum _ _ _
      _ = ∑ i ∈ Finset.equivBitIndices b, 2 ^ (i + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.pow_succ']
  have h2 : ∑ i ∈ Finset.equivBitIndices b, 2 ^ (i + 1) ≤
      ∑ i ∈ Finset.equivBitIndices b, 2 ^ (2 * i + 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : ∑ i ∈ Finset.equivBitIndices b, 2 ^ (2 * i + 1) =
      ∑ j ∈ (Finset.equivBitIndices b).image (2 * · + 1), 2 ^ j :=
    (Finset.sum_image fun _ _ _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega).symm
  have h4 : ∑ j ∈ (Finset.equivBitIndices b).image (2 * · + 1), 2 ^ j ≤ carrylessPair a b := by
    rw [carrylessPair_eq_sum_bitIndices]
    exact Finset.sum_le_sum_of_subset (Finset.subset_union_right)
  omega

/-- `evenBits c ≤ c` for every `c : ℕ`. -/
theorem evenBits_le (c : ℕ) : evenBits c ≤ c := by
  simpa using left_le_carrylessPair (evenBits c) (oddBits c)

/-- `2 * oddBits c ≤ c` for every `c : ℕ`. -/
theorem two_mul_oddBits_le (c : ℕ) : 2 * oddBits c ≤ c := by
  simpa using two_mul_right_le_carrylessPair (evenBits c) (oddBits c)

/-- `oddBits c ≤ c` for every `c : ℕ`. -/
theorem oddBits_le (c : ℕ) : oddBits c ≤ c := by
  have := two_mul_oddBits_le c
  omega

/-- For `evenBits c = 1`, both `evenBits (oddBits c)` and `oddBits (oddBits c)` are strictly less
than `c`. -/
theorem subcodes_lt_of_evenBits_eq_one {c : ℕ} (hc : evenBits c = 1) :
    evenBits (oddBits c) < c ∧ oddBits (oddBits c) < c := by
  have h0 : c ≠ 0 := by
    intro h0
    subst h0
    simp at hc
  have hodd_le := two_mul_oddBits_le c
  have he : evenBits (oddBits c) ≤ oddBits c := evenBits_le _
  have ho : oddBits (oddBits c) ≤ oddBits c := oddBits_le _
  omega

/-! ### Pair Predicate and Primitive Recursiveness -/

/-- The syntactic pair predicate `Pair(c, a, b) ↔ even(c) = a ∧ odd(c) = b`. -/
@[nolint defsWithUnderscore]
def CarrylessPairPred (c a b : ℕ) : Prop :=
  evenBits c = a ∧ oddBits c = b

/-- Definitional unfolding of `CarrylessPairPred`. -/
theorem carrylessPairPred_def (c a b : ℕ) :
    CarrylessPairPred c a b = (evenBits c = a ∧ oddBits c = b) := by
  rfl

/-- `Pair(c, a, b)` holds if and only if `c = π_CL(a, b)`. -/
@[simp]
theorem carrylessPairPred_iff_eq {c a b : ℕ} :
    CarrylessPairPred c a b ↔ c = carrylessPair a b := by
  constructor
  · rintro ⟨ha, hb⟩
    rw [← carrylessPair_evenBits_oddBits c, ha, hb]
  · rintro rfl
    exact ⟨evenBits_carrylessPair a b, oddBits_carrylessPair a b⟩

/-- `evenBits` is primitive recursive. -/
theorem primrec_evenBits : Primrec evenBits := by
  have hterm : Primrec₂ fun (c i : ℕ) ↦ if c.testBit (2 * i) then 2 ^ i else 0 := by
    have htest : PrimrecPred fun p : ℕ × ℕ ↦ p.1.testBit (2 * p.2) = true :=
      Primrec.eq.comp (Primrec.nat_testBit.comp Primrec.fst
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) (Primrec.const true)
    exact (Primrec.ite htest (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)
      (Primrec.const 0)).to₂
  exact (Primrec.finset_sum_range Primrec.id hterm).of_eq fun c ↦ (evenBits_def c).symm

/-- `oddBits` is primitive recursive. -/
theorem primrec_oddBits : Primrec oddBits := by
  have hterm : Primrec₂ fun (c i : ℕ) ↦ if c.testBit (2 * i + 1) then 2 ^ i else 0 := by
    have htest : PrimrecPred fun p : ℕ × ℕ ↦ p.1.testBit (2 * p.2 + 1) = true :=
      Primrec.eq.comp (Primrec.nat_testBit.comp Primrec.fst
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
        (Primrec.const true)
    exact (Primrec.ite htest (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)
      (Primrec.const 0)).to₂
  exact (Primrec.finset_sum_range Primrec.id hterm).of_eq fun c ↦ (oddBits_def c).symm

/-- `carrylessPair` is binary primitive recursive. -/
theorem primrec₂_carrylessPair : Primrec₂ carrylessPair := by
  have h1 : Primrec₂ fun (p : ℕ × ℕ) i ↦ if p.1.testBit i then 2 ^ (2 * i) else 0 := by
    have htest : PrimrecPred fun q : (ℕ × ℕ) × ℕ ↦ q.1.1.testBit q.2 = true :=
      Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const true)
    exact (Primrec.ite htest
      (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 0)).to₂
  have h2 : Primrec₂ fun (p : ℕ × ℕ) i ↦ if p.2.testBit i then 2 ^ (2 * i + 1) else 0 := by
    have htest : PrimrecPred fun q : (ℕ × ℕ) × ℕ ↦ q.1.2.testBit q.2 = true :=
      Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const true)
    exact (Primrec.ite htest
      (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
      (Primrec.const 0)).to₂
  have hs1 : Primrec fun p : ℕ × ℕ ↦
      ∑ i ∈ Finset.range p.1, if p.1.testBit i then 2 ^ (2 * i) else 0 :=
    Primrec.finset_sum_range Primrec.fst h1
  have hs2 : Primrec fun p : ℕ × ℕ ↦
      ∑ i ∈ Finset.range p.2, if p.2.testBit i then 2 ^ (2 * i + 1) else 0 :=
    Primrec.finset_sum_range Primrec.snd h2
  exact (Primrec.nat_add.comp hs1 hs2).to₂.of_eq fun a b ↦ (carrylessPair_def a b).symm

/-- The syntactic pair predicate `CarrylessPairPred` is primitive recursive. -/
theorem primrec_carrylessPairPred :
    PrimrecPred fun t : ℕ × ℕ × ℕ ↦ CarrylessPairPred t.1 t.2.1 t.2.2 := by
  have he : PrimrecPred fun t : ℕ × ℕ × ℕ ↦ evenBits t.1 = t.2.1 :=
    Primrec.eq.comp (primrec_evenBits.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have ho : PrimrecPred fun t : ℕ × ℕ × ℕ ↦ oddBits t.1 = t.2.2 :=
    Primrec.eq.comp (primrec_oddBits.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact (he.and ho).of_eq fun _ ↦ (by rw [carrylessPairPred_def])

end Papers.arxiv_2510_08934
