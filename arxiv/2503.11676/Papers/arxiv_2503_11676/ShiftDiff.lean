module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11676.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangle Subset Sums and Shift-Difference Bounds

This module develops finite subset-sum and additive-combinatorial infrastructure on rectangles of
powers $p^a q^b$ and finite integer sets, supporting the proof of the Birch--Erdős completeness
theorem in Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and $m$-ary partitions*
(`arXiv:2503.11676v3`):

* Finite exponent rectangles `qPowRect B k`, pair evaluation `evalPair p q`, and the rectangle
  subset-sum predicate `isRectSum p q B k x`.
* The symmetric-difference shift metric `shiftDiff A z = |A ∆ (A + z)|` on `Finset ℤ` and its
  Bézout subadditivity bound from triple shift intersections.
* Interval-extraction lemmas finding an interval `[a, a + W]` inside a dense subset with small
  upper boundary or few missing elements.

## Main declarations

* `Papers.«arxiv-2503.11676».qPowRect`, `Papers.«arxiv-2503.11676».evalPair`,
  `Papers.«arxiv-2503.11676».isRectSum`
* `Papers.«arxiv-2503.11676».evalPair_inj`, `Papers.«arxiv-2503.11676».subsetSum_mem_expRepSet`,
  `Papers.«arxiv-2503.11676».isRectSum_add_step`,
  `Papers.«arxiv-2503.11676».isRectSum_subset_expRep`
* `Papers.«arxiv-2503.11676».shiftDiff`,
  `Papers.«arxiv-2503.11676».shiftDiff_one_le_of_inter_triple`
* `Papers.«arxiv-2503.11676».exists_interval_of_few_boundary`,
  `Papers.«arxiv-2503.11676».exists_interval_of_few_missing`,
  `Papers.«arxiv-2503.11676».boundary_card_le_shiftDiff`

## Source correspondence

* Supporting infrastructure for the Birch--Erdős theorem (Section 1) and `\label{lemma}`
  (Section 2).
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators symmDiff

/-! ### 1. Finite Subset-Sum Arithmetic and Modular Helpers -/

/-- If every term of a finite sum is congruent to `c` modulo `m`, then the sum is congruent to
`s.card * c` modulo `m`. -/
theorem modEq_sum_const {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c m : ℕ)
    (hf : ∀ i ∈ s, f i ≡ c [MOD m]) :
    ∑ i ∈ s, f i ≡ s.card * c [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.card_empty, zero_mul]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul,
      add_comm (s.card * c) c]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If `q ^ e ≡ 1 [MOD m]`, then `q ^ (k * e) ≡ 1 [MOD m]` for every `k : ℕ`. -/
theorem modEq_pow_mul_one {m e : ℕ} (q k : ℕ) (hmod : q ^ e ≡ 1 [MOD m]) :
    q ^ (k * e) ≡ 1 [MOD m] := by
  rw [mul_comm, pow_mul]
  simpa using hmod.pow k

/-- The finite exponent rectangle `{0, ..., k - 1} × {0, ..., B}` in `ℕ × ℕ`. -/
def qPowRect (B k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range k ×ˢ Finset.range (B + 1)

theorem qPowRect_def (B k : ℕ) :
    qPowRect B k = Finset.range k ×ˢ Finset.range (B + 1) := by
  rfl

@[simp, grind =]
theorem mem_qPowRect_iff {B k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ qPowRect B k ↔ ab.1 < k ∧ ab.2 < B + 1 := by
  simp [qPowRect]

/-- Evaluation of an exponent pair `(a, b)` at bases `p` and `q` as `p ^ a * q ^ b`. -/
def evalPair (p q : ℕ) (ab : ℕ × ℕ) : ℕ :=
  p ^ ab.1 * q ^ ab.2

theorem evalPair_def (p q : ℕ) :
    evalPair p q = fun ab ↦ p ^ ab.1 * q ^ ab.2 := by
  rfl

@[simp, grind =]
theorem evalPair_apply (p q : ℕ) (ab : ℕ × ℕ) :
    evalPair p q ab = p ^ ab.1 * q ^ ab.2 := by
  rfl

/-- For coprime `p, q > 1`, the evaluation map `evalPair p q` is injective on `ℕ × ℕ`. -/
theorem evalPair_inj {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q) :
    Function.Injective (evalPair p q) := by
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  obtain ⟨h1, h2⟩ := expPair_inj hp hq hcop h
  exact Prod.ext h1 h2

/-- For coprime `p, q > 1`, the image of any finite set `S` of exponent pairs under `evalPair p q`
forms a valid representation in `expRepSet p q` of its pair sum. -/
theorem subsetSum_mem_expRepSet {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) (S : Finset (ℕ × ℕ)) :
    S.image (evalPair p q) ∈ expRepSet p q (∑ ab ∈ S, evalPair p q ab) := by
  rw [mem_expRepSet_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, _, rfl⟩
    exact pow_mul_pow_mem_expPairSet p q a b
  · rw [Finset.sum_image (fun a _ b _ h ↦ evalPair_inj hp hq hcop h)]
    rfl

/-- Predicate that `x` is a sum of `evalPair p q` over a subset of the rectangle `qPowRect B k`. -/
def isRectSum (p q B k x : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S ⊆ qPowRect B k ∧ ∑ ab ∈ S, evalPair p q ab = x

@[simp, grind =]
theorem isRectSum_iff {p q B k x : ℕ} :
    isRectSum p q B k x ↔
      ∃ S : Finset (ℕ × ℕ), S ⊆ qPowRect B k ∧ ∑ ab ∈ S, evalPair p q ab = x := by
  rfl

/-- Zero is always representable as the empty subset sum in `qPowRect B k`. -/
theorem isRectSum_zero (p q B k : ℕ) : isRectSum p q B k 0 := by
  exact ⟨∅, Finset.empty_subset _, by simp⟩

/-- Inductive step for rectangle subset sums: if `s` is a subset sum of `{q ^ b : b ≤ B}` and `x`
satisfies `isRectSum p q B k x`, then `s + p * x` satisfies `isRectSum p q B (k + 1) (s + p * x)`.
-/
theorem isRectSum_add_step {p q B k s x : ℕ}
    (hs : ∃ T : Finset ℕ, T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s)
    (hx : isRectSum p q B k x) :
    isRectSum p q B (k + 1) (s + p * x) := by
  rcases hs with ⟨T, hT, rfl⟩
  rcases hx with ⟨S, hS, rfl⟩
  let T0 : Finset (ℕ × ℕ) := T.image (fun b ↦ (0, b))
  let S1 : Finset (ℕ × ℕ) := S.image (fun ab ↦ (ab.1 + 1, ab.2))
  have hdisj : Disjoint T0 S1 := by
    rw [Finset.disjoint_left]
    intro ab hab1 hab2
    rcases Finset.mem_image.mp hab1 with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hab2 with ⟨ab', _, hab'⟩
    have := congrArg Prod.fst hab'
    simp at this
  refine ⟨T0 ∪ S1, Finset.union_subset ?_ ?_, ?_⟩
  · intro ab hab
    rcases Finset.mem_image.mp hab with ⟨b, hb, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), hT hb⟩
  · intro ab hab
    rcases Finset.mem_image.mp hab with ⟨ab', hab', rfl⟩
    have hmem := Finset.mem_product.mp (hS hab')
    rw [Finset.mem_range] at hmem
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hmem.2⟩
  · rw [Finset.sum_union hdisj]
    have hsumT : ∑ ab ∈ T0, evalPair p q ab = ∑ b ∈ T, q ^ b := by
      dsimp only [T0]
      rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using congrArg Prod.snd h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [evalPair]
    have hsumS : ∑ ab ∈ S1, evalPair p q ab = p * ∑ ab ∈ S, evalPair p q ab := by
      dsimp only [S1]
      have hinjS : Set.InjOn (fun ab : ℕ × ℕ ↦ (ab.1 + 1, ab.2)) S := by
        rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        dsimp only at h
        injection h with h1 h2
        exact Prod.ext (by omega) h2
      rw [Finset.sum_image hinjS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      simp [evalPair, pow_succ', mul_assoc]
    rw [hsumT, hsumS]

/-- For coprime `p, q > 1`, any `x` satisfying `isRectSum p q B k x` admits a representation in
`expRepSet p q x` supported in the image of `Finset.range k ×ˢ Finset.range (B + 1)`. -/
theorem isRectSum_subset_expRep {p q B k x : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) (hx : isRectSum p q B k x) :
    ∃ F : Finset ℕ, F ∈ expRepSet p q x ∧
      F ⊆ (Finset.range k ×ˢ Finset.range (B + 1)).image (fun ab ↦ p ^ ab.1 * q ^ ab.2) := by
  rcases hx with ⟨S, hS, rfl⟩
  refine ⟨S.image (evalPair p q), subsetSum_mem_expRepSet hp hq hcop S, ?_⟩
  rw [← qPowRect_def, ← evalPair_def]
  exact Finset.image_subset_image hS

/-! ### 2. Shift-Difference Metric and Bézout Step on `Finset ℤ` -/

/-- Cardinality of the symmetric difference `A ∆ (A + z)` of a finite integer set `A` with its
translate by `z`. -/
noncomputable def shiftDiff (A : Finset ℤ) (z : ℤ) : ℕ :=
  (A ∆ (A.image (· + z))).card

theorem shiftDiff_def (A : Finset ℤ) (z : ℤ) :
    shiftDiff A z = (A ∆ (A.image (· + z))).card := by
  rfl

private lemma shiftDiff_zero (A : Finset ℤ) : shiftDiff A 0 = 0 := by
  have himg : A.image (· + (0 : ℤ)) = A := by
    ext x; simp
  rw [shiftDiff, himg, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]

private lemma shiftDiff_neg (A : Finset ℤ) (z : ℤ) : shiftDiff A (-z) = shiftDiff A z := by
  rw [shiftDiff, shiftDiff]
  have hinj : Function.Injective (· + z : ℤ → ℤ) := fun a b h ↦ by dsimp only at h; omega
  have h1 : (A.image (· + (-z))).image (· + z) = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hx
      exact ⟨x - z, ⟨x, hx, by ring⟩, by ring⟩
  calc
    (A ∆ (A.image (· + (-z)))).card
      = ((A ∆ (A.image (· + (-z)))).image (· + z)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ = ((A.image (· + z)) ∆ ((A.image (· + (-z))).image (· + z))).card := by
        rw [Finset.image_symmDiff _ _ hinj]
    _ = ((A.image (· + z)) ∆ A).card := by rw [h1]
    _ = (A ∆ (A.image (· + z))).card := by rw [symmDiff_comm]

private lemma shiftDiff_add_le (A : Finset ℤ) (z₁ z₂ : ℤ) :
    shiftDiff A (z₁ + z₂) ≤ shiftDiff A z₁ + shiftDiff A z₂ := by
  rw [shiftDiff, shiftDiff, shiftDiff]
  have hinj₂ : Function.Injective (· + z₂ : ℤ → ℤ) := fun a b h ↦ by dsimp only at h; omega
  have himg_comp : A.image (· + (z₁ + z₂)) = (A.image (· + z₁)).image (· + z₂) := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a + z₁, ⟨a, ha, rfl⟩, by ring⟩
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by ring⟩
  have hsub : A ∆ ((A.image (· + z₁)).image (· + z₂)) ⊆
      (A ∆ (A.image (· + z₂))) ∪
        ((A ∆ (A.image (· + z₁))).image (· + z₂)) := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rw [Finset.mem_union]
    by_cases hx2 : x ∈ A.image (· + z₂)
    · rcases hx with ⟨hxA, hx12⟩ | ⟨hx12, hxA⟩
      · right
        rcases Finset.mem_image.mp hx2 with ⟨y, hyA, rfl⟩
        refine Finset.mem_image.mpr
          ⟨y, Finset.mem_symmDiff.mpr (Or.inl ⟨hyA, fun hy1 ↦ hx12 ?_⟩), rfl⟩
        exact Finset.mem_image.mpr ⟨y, hy1, rfl⟩
      · left; exact Finset.mem_symmDiff.mpr (Or.inr ⟨hx2, hxA⟩)
    · rcases hx with ⟨hxA, hx12⟩ | ⟨hx12, hxA⟩
      · left; exact Finset.mem_symmDiff.mpr (Or.inl ⟨hxA, hx2⟩)
      · right
        rcases Finset.mem_image.mp hx12 with ⟨y, hy1, rfl⟩
        refine Finset.mem_image.mpr
          ⟨y, Finset.mem_symmDiff.mpr (Or.inr ⟨hy1, fun hyA ↦ hx2 ?_⟩), rfl⟩
        exact Finset.mem_image.mpr ⟨y, hyA, rfl⟩
  rw [himg_comp]
  have hle1 : (A ∆ ((A.image (· + z₁)).image (· + z₂))).card ≤
      ((A ∆ (A.image (· + z₂))) ∪ ((A ∆ (A.image (· + z₁))).image (· + z₂))).card :=
    Finset.card_le_card hsub
  have hle2 : ((A ∆ (A.image (· + z₂))) ∪ ((A ∆ (A.image (· + z₁))).image (· + z₂))).card ≤
      (A ∆ (A.image (· + z₂))).card + ((A ∆ (A.image (· + z₁))).image (· + z₂)).card :=
    Finset.card_union_le _ _
  rw [Finset.card_image_of_injective _ hinj₂] at hle2
  omega

private lemma shiftDiff_intCast_mul_le (A : Finset ℤ) (z : ℤ) (n : ℕ) :
    shiftDiff A ((n : ℤ) * z) ≤ n * shiftDiff A z := by
  induction n with
  | zero => simp [shiftDiff_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.succ_mul]
    have h1 := shiftDiff_add_le A ((n : ℤ) * z) z
    omega

private lemma shiftDiff_mul_le (A : Finset ℤ) (k z : ℤ) :
    shiftDiff A (k * z) ≤ k.natAbs * shiftDiff A z := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]
    exact shiftDiff_intCast_mul_le A z k.natAbs
  · conv_lhs => rw [hk, neg_mul, shiftDiff_neg]
    exact shiftDiff_intCast_mul_le A z k.natAbs

private lemma shiftDiff_le_two_mul_sub_inter (A : Finset ℤ) (d : ℕ) :
    shiftDiff A (d : ℤ) ≤ 2 * (A.card - (A ∩ A.image (· + (d : ℤ))).card) := by
  rw [shiftDiff]
  have hinj : Function.Injective (· + (d : ℤ) : ℤ → ℤ) := fun a b h ↦ by dsimp only at h; omega
  have himg : (A.image (· + (d : ℤ))).card = A.card := Finset.card_image_of_injective A hinj
  have h1 : (A \ A.image (· + (d : ℤ))).card = A.card - (A ∩ A.image (· + (d : ℤ))).card := by
    have hs := Finset.card_sdiff_add_card_inter A (A.image (· + (d : ℤ)))
    omega
  have h2 : (A.image (· + (d : ℤ)) \ A).card = A.card - (A ∩ A.image (· + (d : ℤ))).card := by
    have hs := Finset.card_sdiff_add_card_inter (A.image (· + (d : ℤ))) A
    rw [Finset.inter_comm] at hs
    omega
  rw [Finset.symmDiff_def]
  have hu := Finset.card_union_le (A \ A.image (· + (d : ℤ))) (A.image (· + (d : ℤ)) \ A)
  omega

/-- If `d₁` and `d₂` satisfy a Bézout identity `u * d₁ + v * d₂ = 1` with `|u| + |v| ≤ C_uv` and
the triple intersection `M ∩ (M + d₁) ∩ (M + d₂)` has size at least `M.card - T`, then
`shiftDiff M 1 ≤ 2 * C_uv * T`. -/
theorem shiftDiff_one_le_of_inter_triple {M : Finset ℤ} {d₁ d₂ C_uv T : ℕ}
    (hBez : ∃ u v : ℤ, u * (d₁ : ℤ) + v * (d₂ : ℤ) = 1 ∧ u.natAbs + v.natAbs ≤ C_uv)
    (hT : M.card - T ≤ (M ∩ M.image (· + (d₁ : ℤ)) ∩ M.image (· + (d₂ : ℤ))).card) :
    shiftDiff M 1 ≤ 2 * C_uv * T := by
  rcases hBez with ⟨u, v, huv, hC⟩
  have hle₁ : (M ∩ M.image (· + (d₁ : ℤ)) ∩ M.image (· + (d₂ : ℤ))).card ≤
      (M ∩ M.image (· + (d₁ : ℤ))).card := by
    refine Finset.card_le_card fun x hx ↦ (Finset.mem_inter.mp hx).1
  have hle₂ : (M ∩ M.image (· + (d₁ : ℤ)) ∩ M.image (· + (d₂ : ℤ))).card ≤
      (M ∩ M.image (· + (d₂ : ℤ))).card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1, (Finset.mem_inter.mp hx).2⟩
  have hs₁ : shiftDiff M (d₁ : ℤ) ≤ 2 * T := by
    have := shiftDiff_le_two_mul_sub_inter M d₁
    omega
  have hs₂ : shiftDiff M (d₂ : ℤ) ≤ 2 * T := by
    have := shiftDiff_le_two_mul_sub_inter M d₂
    omega
  calc
    shiftDiff M 1 = shiftDiff M (u * (d₁ : ℤ) + v * (d₂ : ℤ)) := by rw [huv]
    _ ≤ shiftDiff M (u * (d₁ : ℤ)) + shiftDiff M (v * (d₂ : ℤ)) := shiftDiff_add_le M _ _
    _ ≤ u.natAbs * shiftDiff M (d₁ : ℤ) + v.natAbs * shiftDiff M (d₂ : ℤ) :=
        Nat.add_le_add (shiftDiff_mul_le M u d₁) (shiftDiff_mul_le M v d₂)
    _ ≤ u.natAbs * (2 * T) + v.natAbs * (2 * T) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hs₁) (Nat.mul_le_mul_left _ hs₂)
    _ = 2 * (u.natAbs + v.natAbs) * T := by ring
    _ ≤ 2 * C_uv * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 hC)

/-! ### 3. Block Extraction From Small Missing Density or Small Boundary -/

/-- If a finite set `R ⊆ ℕ` has strictly fewer than `R.card / W` right-boundary points `x ∈ R`
with `x + 1 ∉ R` (stated multiplicatively as `W * |{x ∈ R : x + 1 ∉ R}| < |R|`), then `R` contains
an entire interval `Finset.Icc a (a + W)`. -/
theorem exists_interval_of_few_boundary {W : ℕ} {R : Finset ℕ}
    (hstep : W * (R.filter (fun x ↦ x + 1 ∉ R)).card < R.card) :
    ∃ a : ℕ, Finset.Icc a (a + W) ⊆ R := by
  classical
  let B := R.filter (fun x ↦ x + 1 ∉ R)
  by_contra hno
  push Not at hno
  have hreach : ∀ x ∈ R, ∃ b ∈ B, x ≤ b ∧ b < x + W := by
    intro x hxR
    have hnot : ¬ Finset.Icc x (x + W) ⊆ R := hno x
    rw [Finset.not_subset] at hnot
    obtain ⟨y, hyIcc, hyNotR⟩ := hnot
    rw [Finset.mem_Icc] at hyIcc
    have hxy : x < y := by
      rcases eq_or_lt_of_le hyIcc.1 with rfl | hlt
      · exact absurd hxR hyNotR
      · exact hlt
    let G := (Finset.Ico x y).filter (fun z ↦ z ∈ R)
    have hxG : x ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hxy⟩, hxR⟩
    let z := G.max' ⟨x, hxG⟩
    have hzmem := Finset.mem_filter.mp (G.max'_mem ⟨x, hxG⟩)
    have hzIco := Finset.mem_Ico.mp hzmem.1
    have hz1 : z + 1 ∉ R := by
      intro hz1R
      by_cases hzy : z + 1 < y
      · have hz1G : z + 1 ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hzy⟩, hz1R⟩
        have hle := Finset.le_max' G (z + 1) hz1G
        omega
      · have : z + 1 = y := by omega
        rw [this] at hz1R
        exact hyNotR hz1R
    refine ⟨z, Finset.mem_filter.mpr ⟨hzmem.2, hz1⟩, hzIco.1, by omega⟩
  have hsub : R ⊆ B.biUnion (fun b ↦ Finset.Icc (b + 1 - W) b) := by
    intro x hxR
    obtain ⟨b, hbB, hxb, hbxW⟩ := hreach x hxR
    refine Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_Icc.mpr ⟨?_, hxb⟩⟩
    omega
  have hcard_Icc : ∀ b : ℕ, (Finset.Icc (b + 1 - W) b).card ≤ W := by
    intro b
    rw [Nat.card_Icc]
    omega
  have hle_bi : (B.biUnion (fun b ↦ Finset.Icc (b + 1 - W) b)).card ≤ B.card * W := by
    calc
      (B.biUnion (fun b ↦ Finset.Icc (b + 1 - W) b)).card
        ≤ ∑ b ∈ B, (Finset.Icc (b + 1 - W) b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, W := Finset.sum_le_sum fun b _ ↦ hcard_Icc b
      _ = B.card * W := by simp
  have hleR := (Finset.card_le_card hsub).trans hle_bi
  nlinarith

/-- Pigeonhole block extraction: if `(M.card + 1) * (W + 1) ≤ U + 1 - L`, then `Finset.Icc L U`
contains a subinterval `Finset.Icc a (a + W)` disjoint from `M`. -/
theorem exists_interval_of_few_missing {L U W : ℕ} {M : Finset ℕ}
    (hgap : (M.card + 1) * (W + 1) ≤ U + 1 - L) :
    ∃ a : ℕ, Finset.Icc a (a + W) ⊆ Finset.Icc L U ∧
      Disjoint (Finset.Icc a (a + W)) M := by
  let Q := (U + 1 - L) / (W + 1)
  have hQ : M.card < Q := by
    have h1 : M.card + 1 ≤ (U + 1 - L) / (W + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hgap
    omega
  have hno_all : ∃ j ∈ Finset.range Q,
      Disjoint (Finset.Icc (L + j * (W + 1)) (L + j * (W + 1) + W)) M := by
    by_contra hnone
    push Not at hnone
    have hex : ∀ j ∈ Finset.range Q,
        ∃ x ∈ M, x ∈ Finset.Icc (L + j * (W + 1)) (L + j * (W + 1) + W) := by
      intro j hj
      have hnd := hnone j hj
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxI, hxM⟩
      exact ⟨x, hxM, hxI⟩
    choose f hfM hfI using fun j : {j // j ∈ Finset.range Q} ↦ hex j.1 j.2
    have hinj : Function.Injective f := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hEq
      have h1 := Finset.mem_Icc.mp (hfI ⟨j₁, hj₁⟩)
      have h2 := Finset.mem_Icc.mp (hfI ⟨j₂, hj₂⟩)
      dsimp only at h1 h2
      rw [hEq] at h1
      have hjEq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j₁ + 1) * (W + 1) ≤ j₂ * (W + 1) := Nat.mul_le_mul_right _ hlt
          rw [add_mul, one_mul] at this
          omega
        · have : (j₂ + 1) * (W + 1) ≤ j₁ * (W + 1) := Nat.mul_le_mul_right _ hgt
          rw [add_mul, one_mul] at this
          omega
      exact Subtype.ext hjEq
    have hcard_lt : M.card < Fintype.card {j // j ∈ Finset.range Q} := by
      simpa using hQ
    have hsub : Finset.univ.image f ⊆ M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hfM j
    have hle : Fintype.card {j // j ∈ Finset.range Q} ≤ M.card := by
      calc
        Fintype.card {j // j ∈ Finset.range Q}
          = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ M.card := Finset.card_le_card hsub
    omega
  obtain ⟨j, hj, hdisj⟩ := hno_all
  rw [Finset.mem_range] at hj
  refine ⟨L + j * (W + 1), ?_, hdisj⟩
  have hQpos : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  have hLU1 : L ≤ U + 1 := by
    by_contra hlt
    have : U + 1 - L = 0 := by omega
    have hQ0 : Q = 0 := by dsimp [Q]; rw [this, Nat.zero_div]
    omega
  have hmul : (j + 1) * (W + 1) ≤ Q * (W + 1) := Nat.mul_le_mul_right _ hj
  have hdiv : Q * (W + 1) ≤ U + 1 - L := Nat.div_mul_le_self _ _
  have hexpand : (j + 1) * (W + 1) = j * (W + 1) + W + 1 := by ring
  rw [Finset.Icc_subset_Icc_iff (by omega)]
  refine ⟨Nat.le_add_right L _, ?_⟩
  omega

/-- For `R ⊆ Finset.Icc L U` with complement `M = Finset.Icc L U \ R`, the number of right-boundary
points `x ∈ R` with `x + 1 ∉ R` is at most `shiftDiff (M.image Nat.cast) 1 + 1`. -/
theorem boundary_card_le_shiftDiff {L U : ℕ} {R M : Finset ℕ}
    (hRsub : R ⊆ Finset.Icc L U) (hM : M = Finset.Icc L U \ R) :
    (R.filter (fun x ↦ x + 1 ∉ R)).card ≤
      shiftDiff (M.image (Nat.cast : ℕ → ℤ)) 1 + 1 := by
  let M_int : Finset ℤ := M.image (Nat.cast : ℕ → ℤ)
  let B := R.filter (fun x ↦ x + 1 ∉ R)
  have hsub : B.image (fun x : ℕ ↦ ((x : ℤ) + 1)) ⊆
      insert ((U : ℤ) + 1) (M_int \ M_int.image (· + (1 : ℤ))) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxB, rfl⟩
    have hxB' := Finset.mem_filter.mp hxB
    have hxR : x ∈ R := hxB'.1
    have hx1R : x + 1 ∉ R := hxB'.2
    have hxI := Finset.mem_Icc.mp (hRsub hxR)
    rw [Finset.mem_insert, Finset.mem_sdiff]
    rcases eq_or_lt_of_le hxI.2 with rfl | hlt
    · left; ring
    · right
      have hx1I : x + 1 ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, hlt⟩
      have hx1M : x + 1 ∈ M := by rw [hM]; exact Finset.mem_sdiff.mpr ⟨hx1I, hx1R⟩
      have hxNotM : x ∉ M := by rw [hM, Finset.mem_sdiff]; exact fun h ↦ h.2 hxR
      refine ⟨Finset.mem_image.mpr ⟨x + 1, hx1M, by push_cast; rfl⟩, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, hz, hz1⟩
      rcases Finset.mem_image.mp hz with ⟨w, hwM, rfl⟩
      have hwEq : w = x := by omega
      rw [hwEq] at hwM
      exact hxNotM hwM
  have hinj : Function.Injective (fun x : ℕ ↦ ((x : ℤ) + 1)) := fun a b h ↦ by
    dsimp only at h; omega
  have hle1 : B.card ≤ 1 + (M_int \ M_int.image (· + (1 : ℤ))).card := by
    calc B.card = (B.image (fun x : ℕ ↦ ((x : ℤ) + 1))).card :=
          (Finset.card_image_of_injective B hinj).symm
      _ ≤ (insert ((U : ℤ) + 1) (M_int \ M_int.image (· + (1 : ℤ)))).card :=
          Finset.card_le_card hsub
      _ ≤ (M_int \ M_int.image (· + (1 : ℤ))).card + 1 := Finset.card_insert_le _ _
      _ = 1 + (M_int \ M_int.image (· + (1 : ℤ))).card := add_comm _ _
  have hle2 : (M_int \ M_int.image (· + (1 : ℤ))).card ≤ shiftDiff M_int 1 := by
    rw [shiftDiff]
    exact Finset.card_le_card Finset.symmDiff_subset_sdiff
  dsimp only [B, M_int] at hle1 hle2
  omega

end Papers.arxiv_2503_11676
