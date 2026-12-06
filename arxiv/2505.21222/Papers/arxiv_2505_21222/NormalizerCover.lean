module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Lisi, Luca Sabatini, "Sylow
   subgroups for distinct primes and intersection of nilpotent subgroups", arXiv:2505.21222,
   https://arxiv.org/abs/2505.21222, DOI: https://doi.org/10.1016/j.jalgebra.2025.12.028.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SylowIntersection.Defs

import PaperLib.GroupTheory.SylowIntersection.NormalizerCover

/-!
# Normalizer Coverings, Two-Prime Transitivity, and Synchronization Corollaries

This module formalizes Section 3 and the corresponding Section 1 theorems, remarks, and corollaries
of `Syl_Sync_Small.tex`:

1. **Normalizer-factorization synchronization**: if `N_G(P₁) * N_G(P₂) = G` for Sylow subgroups
   `P₁ : Sylow p₁ G` and `P₂ : Sylow p₂ G`, then for all `Q₁ : Sylow p₁ G` and `Q₂ : Sylow p₂ G`
   the simultaneous-conjugation set `{x : G | x • P₁ = Q₁ ∧ x • P₂ = Q₂}` has cardinality exactly
   `|N_G(P₁) ∩ N_G(P₂)|` (hence at least `|N_G(P₁) ∩ N_G(P₂)|` and is nonempty).
2. **Two-prime transitivity and three-prime counterexample**: if `|G| = p ^ α * q ^ β` for primes
   `p, q`, then `G` acts transitively on `Group.DistinctSylowProduct G` (hence satisfies
   `Group.SylowSynchronizationFor G`). This fails for three primes, witnessed by
   `ZMod 7 ⋊ (ZMod 7)ˣ` of order `42 = 2 * 3 * 7`.
3. **Sylow-normalizer non-covering theorem and sharpness**: a finite group cannot be covered by
   normalizers of non-normal Sylow subgroups for distinct primes; equivalently, some `x : G` moves
   every such Sylow subgroup simultaneously. Distinctness of the primes is essential:
   `Equiv.Perm (Fin 4)` is covered by the union of all its non-normal Sylow normalizers.
4. **Core-intersection synchronization under index bound**: if `|P_i : O_{p_i}(G)| ≤ p_i` for
   Sylow subgroups `P_i` at distinct primes `p_i`, then there exists `x : G` with
   `P_i ⊓ (x • P_i) = O_{p_i}(G)` for all `i`.

## Main declarations

- `Papers.arxiv_2505_21222.Sylow.natCard_smul_eq_pair_of_normalizer_mul_eq_univ`,
  `Papers.arxiv_2505_21222.Sylow.exists_smul_eq_pair_of_normalizer_mul_eq_univ`: simultaneous
  conjugation counting and existence under `N_G(P₁) * N_G(P₂) = G`.
- `Papers.arxiv_2505_21222.Group.isPretransitive_distinctSylowProduct_of_natCard_eq_prime_pow_mul`
  and `Papers.arxiv_2505_21222.Group.sylowSynchronizationFor_of_natCard_eq_prime_pow_mul`:
  transitivity on `Group.DistinctSylowProduct G` and Sylow synchronization for `p^α q^β`-groups.
- `Papers.arxiv_2505_21222.zmodSevenUnitsAction`,
  `Papers.arxiv_2505_21222.zmodSevenUnitsAction_apply`,
  `Papers.arxiv_2505_21222.ZModSevenSemidirectUnits`,
  `Papers.arxiv_2505_21222.Group.natCard_zmodSevenSemidirectUnits`,
  `Papers.arxiv_2505_21222.Group.not_isPretransitive_distinctSylowProduct_zmodSevenSemidirectUnits`
  (three-prime counterexample of order `42 = 2 * 3 * 7`).
- `Papers.arxiv_2505_21222.Sylow.iUnion_normalizer_ne_univ`,
  `Papers.arxiv_2505_21222.Sylow.exists_smul_ne_of_not_normal`: non-covering by non-normal
  Sylow normalizers for distinct primes and equivalent simultaneous-movement form.
- `Papers.arxiv_2505_21222.Sylow.iUnion_normalizer_perm_fin_four_eq_univ`: sharpness witness on
  `Equiv.Perm (Fin 4)` showing distinctness of primes is essential.
- `Papers.arxiv_2505_21222.Sylow.exists_conj_inf_eq_pCore_of_index_pCore_le_prime`: simultaneous
  core-intersection corollary when `|P_i : O_{p_i}(G)| ≤ p_i`.

## Source correspondence

- `Syl_Sync_Small.tex`:
  - `\label{lemSyn}` (Lemma 3.2):
    `Papers.arxiv_2505_21222.Sylow.natCard_smul_eq_pair_of_normalizer_mul_eq_univ`,
    `Papers.arxiv_2505_21222.Sylow.exists_smul_eq_pair_of_normalizer_mul_eq_univ` (strictly
    generalizes `\label{lemSyn}` by dropping the unused hypothesis `p₁ ≠ p₂` and strengthening
    the lower bound `≥` to exact equality `=`).
  - `\label{thTwoPrimes}` (Theorem 1.1):
    `Papers.arxiv_2505_21222.Group.isPretransitive_distinctSylowProduct_of_natCard_eq_prime_pow_mul`
    and `Papers.arxiv_2505_21222.Group.sylowSynchronizationFor_of_natCard_eq_prime_pow_mul`.
  - Lines 216–219 (three-prime counterexample remark):
    `Papers.arxiv_2505_21222.zmodSevenUnitsAction`,
    `Papers.arxiv_2505_21222.zmodSevenUnitsAction_apply`,
    `Papers.arxiv_2505_21222.ZModSevenSemidirectUnits`,
    `Papers.arxiv_2505_21222.Group.natCard_zmodSevenSemidirectUnits`,
    `Papers.arxiv_2505_21222.Group`
      `.not_isPretransitive_distinctSylowProduct_zmodSevenSemidirectUnits`
    (counterexample of order `42 = 2 * 3 * 7`).
  - `\label{thUnion}` (Theorem 1.2):
    `Papers.arxiv_2505_21222.Sylow.iUnion_normalizer_ne_univ`,
    `Papers.arxiv_2505_21222.Sylow.exists_smul_ne_of_not_normal`.
  - Lines 230–231 (`Sym(4)` sharpness remark):
    `Papers.arxiv_2505_21222.Sylow.iUnion_normalizer_perm_fin_four_eq_univ`.
  - Lines 237–240 (Corollary 1.3, unlabelled corollary after Theorem 1.2):
    `Papers.arxiv_2505_21222.Sylow.exists_conj_inf_eq_pCore_of_index_pCore_le_prime`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2505_21222

/-! ### 1. Simultaneous Sylow conjugation under normalizer factorization -/

section NormalizerFactorization

variable {G : Type*} [Group G] [Finite G]

/-- Under a normalizer factorization `N_G(P₁) * N_G(P₂) = G` for Sylow subgroups `P₁ : Sylow p₁ G`
and `P₂ : Sylow p₂ G` at primes `p₁, p₂`, the set of elements simultaneously conjugating
`(P₁, P₂)` to any `(Q₁, Q₂)` has cardinality exactly `|N_G(P₁) ∩ N_G(P₂)|` (and hence at least
`|N_G(P₁) ∩ N_G(P₂)|`). -/
theorem Sylow.natCard_smul_eq_pair_of_normalizer_mul_eq_univ {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (P₁ : Sylow p₁ G) (P₂ : Sylow p₂ G)
    (hmul : ((Subgroup.normalizer (P₁ : Set G) : Subgroup G) : Set G) *
      ((Subgroup.normalizer (P₂ : Set G) : Subgroup G) : Set G) = Set.univ)
    (Q₁ : Sylow p₁ G) (Q₂ : Sylow p₂ G) :
    Nat.card {x : G | x • P₁ = Q₁ ∧ x • P₂ = Q₂} =
      Nat.card ↥(Subgroup.normalizer (P₁ : Set G) ⊓ Subgroup.normalizer (P₂ : Set G)) := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq G P₁ Q₁
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq G P₂ Q₂
  let I : Subgroup G := Subgroup.normalizer (P₁ : Set G)
  let J : Subgroup G := Subgroup.normalizer (P₂ : Set G)
  have hset : {x : G | x • P₁ = Q₁ ∧ x • P₂ = Q₂} =
      ({y} * (I : Set G)) ∩ ({z} * (J : Set G)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_mul, Set.mem_singleton_iff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      refine ⟨⟨y, rfl, y⁻¹ * x, ?_, mul_inv_cancel_left y x⟩,
        ⟨z, rfl, z⁻¹ * x, ?_, mul_inv_cancel_left z x⟩⟩
      · rw [← Sylow.smul_eq_iff_mem_normalizer, mul_smul, hx₁, ← hy, inv_smul_smul]
      · rw [← Sylow.smul_eq_iff_mem_normalizer, mul_smul, hx₂, ← hz, inv_smul_smul]
    · rintro ⟨⟨_, rfl, a, ha, rfl⟩, ⟨_, rfl, b, hb, hEq⟩⟩
      refine ⟨?_, ?_⟩
      · rw [mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr ha, hy]
      · rw [← hEq, mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr hb, hz]
  rw [hset]
  exact Subgroup.natCard_leftCoset_inter_leftCoset_eq_natCard_inf
    (Subgroup.leftCoset_inter_leftCoset_nonempty_of_mul_eq_univ hmul y z)

/-- Existence consequence of `Sylow.natCard_smul_eq_pair_of_normalizer_mul_eq_univ`: under
`N_G(P₁) * N_G(P₂) = G`, for any `(Q₁, Q₂)` there exists `x : G` with `x • P₁ = Q₁` and
`x • P₂ = Q₂`. -/
theorem Sylow.exists_smul_eq_pair_of_normalizer_mul_eq_univ {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (P₁ : Sylow p₁ G) (P₂ : Sylow p₂ G)
    (hmul : ((Subgroup.normalizer (P₁ : Set G) : Subgroup G) : Set G) *
      ((Subgroup.normalizer (P₂ : Set G) : Subgroup G) : Set G) = Set.univ)
    (Q₁ : Sylow p₁ G) (Q₂ : Sylow p₂ G) :
    ∃ x : G, x • P₁ = Q₁ ∧ x • P₂ = Q₂ := by
  have hpos : 0 < Nat.card {x : G | x • P₁ = Q₁ ∧ x • P₂ = Q₂} := by
    rw [Sylow.natCard_smul_eq_pair_of_normalizer_mul_eq_univ hp₁ hp₂ P₁ P₂ hmul Q₁ Q₂]
    exact Nat.card_pos
  obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨x, hx⟩

end NormalizerFactorization

/-! ### 2. Two-prime transitivity and three-prime counterexample -/

section TwoPrimes

private lemma sylow_mul_eq_univ_of_natCard_eq_prime_pow_mul {G : Type*} [Group G] [Finite G]
    {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p ^ α * q ^ β) (P : Sylow p G) (Q : Sylow q G) :
    ((P : Subgroup G) : Set G) * ((Q : Subgroup G) : Set G) = Set.univ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hP_card : Nat.card P = p ^ α := by
    rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero α hp.ne_zero)
      (pow_ne_zero β hq.ne_zero), Finsupp.add_apply, Nat.Prime.factorization_pow hp,
      Nat.Prime.factorization_pow hq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
      add_zero]
  have hQ_card : Nat.card Q = q ^ β := by
    rw [Q.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero α hp.ne_zero)
      (pow_ne_zero β hq.ne_zero), Finsupp.add_apply, Nat.Prime.factorization_pow hp,
      Nat.Prime.factorization_pow hq, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same,
      zero_add]
  have hinf_bot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
    have hcop : Nat.Coprime (Nat.card P) (Nat.card Q) := by
      rw [hP_card, hQ_card]
      exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow
        α β
    have hdvd₁ : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ Nat.card P :=
      Subgroup.card_dvd_of_le inf_le_left
    have hdvd₂ : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ Nat.card Q :=
      Subgroup.card_dvd_of_le inf_le_right
    exact Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd₁ hdvd₂)
  have hmul_inj : Function.Injective (fun ab : P × Q ↦ (ab.1 : G) * (ab.2 : G)) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hEq
    dsimp only at hEq
    have hmem : a₂⁻¹ * a₁ ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := by
      refine ⟨P.mul_mem (P.inv_mem ha₂) ha₁, ?_⟩
      have h1 : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
        calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
          _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [hEq]
          _ = b₂ * b₁⁻¹ := by group
      rw [h1]; exact Q.mul_mem hb₂ (Q.inv_mem hb₁)
    rw [hinf_bot, Subgroup.mem_bot] at hmem
    have ha : a₁ = a₂ := (inv_mul_eq_one.mp hmem).symm
    subst ha
    have hb : b₁ = b₂ := mul_left_cancel hEq
    subst hb; rfl
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype P := Fintype.ofFinite P
  have : Fintype Q := Fintype.ofFinite Q
  have hcard_prod : Fintype.card (P × Q) = Fintype.card G := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hP_card, hQ_card, hcard]
  have hsurj : Function.Surjective (fun ab : P × Q ↦ (ab.1 : G) * (ab.2 : G)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hmul_inj, hcard_prod⟩ |>.2
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩ := hsurj g
  exact Set.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩

private lemma mem_nonNormalSylowPrimes_eq_or_eq {G : Type*} [Group G] [Finite G]
    {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p ^ α * q ^ β)
    {r : ℕ} (hr : r ∈ Group.nonNormalSylowPrimes G) : r = p ∨ r = q := by
  rcases hr with ⟨hr_prime, R, hR_not_norm⟩
  have : Fact r.Prime := ⟨hr_prime⟩
  have hdvd : r ∣ Nat.card G := by
    by_contra hndvd
    have hcardR : Nat.card R = 1 := by
      rw [R.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    exact hR_not_norm (Subgroup.card_eq_one.mp hcardR ▸ inferInstance)
  rw [hcard] at hdvd
  rcases hr_prime.dvd_mul.mp hdvd with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp (hr_prime.dvd_of_dvd_pow h2))

/-- A finite group `G` of order `p ^ α * q ^ β` (with `p, q` prime) acts transitively on
`Group.DistinctSylowProduct G`. -/
theorem Group.isPretransitive_distinctSylowProduct_of_natCard_eq_prime_pow_mul {G : Type*}
    [Group G] [Finite G] {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p ^ α * q ^ β) :
    MulAction.IsPretransitive G (Group.DistinctSylowProduct G) := by
  refine ⟨fun A B ↦ ?_⟩
  by_cases hp_mem : p ∈ Group.nonNormalSylowPrimes G
  · by_cases hq_mem : q ∈ Group.nonNormalSylowPrimes G
    · by_cases hpq : p = q
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G (A ⟨p, hp_mem⟩) (B ⟨p, hp_mem⟩)
        refine ⟨x, funext fun r ↦ ?_⟩
        have hrp : r = ⟨p, hp_mem⟩ := Subtype.ext <| by
          rcases mem_nonNormalSylowPrimes_eq_or_eq hp hq hcard r.2 with h | h
          · exact h
          · exact h.trans hpq.symm
        subst hrp; exact hx
      · let P₁ : Sylow p G := A ⟨p, hp_mem⟩
        let P₂ : Sylow q G := A ⟨q, hq_mem⟩
        let Q₁ : Sylow p G := B ⟨p, hp_mem⟩
        let Q₂ : Sylow q G := B ⟨q, hq_mem⟩
        have hmul_PQ : ((P₁ : Subgroup G) : Set G) * ((P₂ : Subgroup G) : Set G) = Set.univ :=
          sylow_mul_eq_univ_of_natCard_eq_prime_pow_mul hp hq hpq hcard P₁ P₂
        have hmul_N : ((Subgroup.normalizer (P₁ : Set G) : Subgroup G) : Set G) *
            ((Subgroup.normalizer (P₂ : Set G) : Subgroup G) : Set G) = Set.univ :=
          Set.eq_univ_of_subset
            (Set.mul_subset_mul Subgroup.le_normalizer Subgroup.le_normalizer) hmul_PQ
        obtain ⟨x, hx₁, hx₂⟩ :=
          Sylow.exists_smul_eq_pair_of_normalizer_mul_eq_univ hp hq P₁ P₂ hmul_N Q₁ Q₂
        refine ⟨x, funext fun r ↦ ?_⟩
        rcases mem_nonNormalSylowPrimes_eq_or_eq hp hq hcard r.2 with hrp | hrq
        · have hEq : r = ⟨p, hp_mem⟩ := Subtype.ext hrp
          subst hEq; exact hx₁
        · have hEq : r = ⟨q, hq_mem⟩ := Subtype.ext hrq
          subst hEq; exact hx₂
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G (A ⟨p, hp_mem⟩) (B ⟨p, hp_mem⟩)
      refine ⟨x, funext fun r ↦ ?_⟩
      have hrp : r = ⟨p, hp_mem⟩ := Subtype.ext <| by
        rcases mem_nonNormalSylowPrimes_eq_or_eq hp hq hcard r.2 with h | h
        · exact h
        · exact absurd (h ▸ r.2) hq_mem
      subst hrp; exact hx
  · by_cases hq_mem : q ∈ Group.nonNormalSylowPrimes G
    · have : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G (A ⟨q, hq_mem⟩) (B ⟨q, hq_mem⟩)
      refine ⟨x, funext fun r ↦ ?_⟩
      have hrq : r = ⟨q, hq_mem⟩ := Subtype.ext <| by
        rcases mem_nonNormalSylowPrimes_eq_or_eq hp hq hcard r.2 with h | h
        · exact absurd (h ▸ r.2) hp_mem
        · exact h
      subst hrq; exact hx
    · refine ⟨1, funext fun r ↦ ?_⟩
      rcases mem_nonNormalSylowPrimes_eq_or_eq hp hq hcard r.2 with h | h
      · exact absurd (h ▸ r.2) hp_mem
      · exact absurd (h ▸ r.2) hq_mem

/-- Every finite group of order `p ^ α * q ^ β` (with `p, q` prime) satisfies
`Group.SylowSynchronizationFor G`. -/
theorem Group.sylowSynchronizationFor_of_natCard_eq_prime_pow_mul {G : Type*} [Group G] [Finite G]
    {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p ^ α * q ^ β) :
    Group.SylowSynchronizationFor G := by
  have : MulAction.IsPretransitive G (Group.DistinctSylowProduct G) :=
    Group.isPretransitive_distinctSylowProduct_of_natCard_eq_prime_pow_mul hp hq hcard
  exact Group.sylowSynchronizationFor_of_isPretransitive_distinctSylowProduct

/-- The faithful scaling action of `(ZMod 7)ˣ` (cyclic of order `6`) on
`Multiplicative (ZMod 7)`. -/
def zmodSevenUnitsAction : (ZMod 7)ˣ →* MulAut (Multiplicative (ZMod 7)) where
  toFun u :=
    { toFun := fun v ↦ Multiplicative.ofAdd ((u : ZMod 7) * Multiplicative.toAdd v)
      invFun := fun v ↦ Multiplicative.ofAdd (((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) * Multiplicative.toAdd v)
      left_inv := fun v ↦ by
        change Multiplicative.ofAdd (((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) *
          ((u : ZMod 7) * Multiplicative.toAdd v)) = v
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; rfl
      right_inv := fun v ↦ by
        change Multiplicative.ofAdd ((u : ZMod 7) *
          (((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) * Multiplicative.toAdd v)) = v
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; rfl
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd ((u : ZMod 7) *
          (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
          Multiplicative.ofAdd ((u : ZMod 7) * Multiplicative.toAdd a +
            (u : ZMod 7) * Multiplicative.toAdd b)
        rw [mul_add] }
  map_one' := by ext v; simp
  map_mul' u₁ u₂ := by
    ext v
    change (u₁ * u₂ : ZMod 7) * Multiplicative.toAdd v =
      (u₁ : ZMod 7) * ((u₂ : ZMod 7) * Multiplicative.toAdd v)
    rw [mul_assoc]

@[simp, grind =]
theorem zmodSevenUnitsAction_apply (u : (ZMod 7)ˣ) (v : Multiplicative (ZMod 7)) :
    zmodSevenUnitsAction u v = Multiplicative.ofAdd ((u : ZMod 7) * Multiplicative.toAdd v) := rfl

/-- The semidirect product `ZMod 7 ⋊ (ZMod 7)ˣ` of order `42 = 2 * 3 * 7`. -/
abbrev ZModSevenSemidirectUnits :=
  SemidirectProduct (Multiplicative (ZMod 7)) (ZMod 7)ˣ zmodSevenUnitsAction

private def zmodSevenSemidirectUnitsEquivProd :
    ZModSevenSemidirectUnits ≃ Multiplicative (ZMod 7) × (ZMod 7)ˣ :=
  ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma finite_zmodSevenSemidirectUnits : Finite ZModSevenSemidirectUnits :=
  Finite.of_equiv _ zmodSevenSemidirectUnitsEquivProd.symm

/-- `ZModSevenSemidirectUnits` has order `42 = 2 * 3 * 7`. -/
theorem Group.natCard_zmodSevenSemidirectUnits :
    Nat.card ZModSevenSemidirectUnits = 42 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Nat.card_congr zmodSevenSemidirectUnitsEquivProd, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]; decide

private lemma normalizer_sylow_le_inr_zmodSeven {p : ℕ}
    {P : Sylow p ZModSevenSemidirectUnits}
    (hP_le : (P : Subgroup ZModSevenSemidirectUnits) ≤
      (SemidirectProduct.inr : (ZMod 7)ˣ →* ZModSevenSemidirectUnits).range)
    (hP_ne_bot : (P : Subgroup ZModSevenSemidirectUnits) ≠ ⊥) :
    Subgroup.normalizer (P : Set ZModSevenSemidirectUnits) =
      (SemidirectProduct.inr : (ZMod 7)ˣ →* ZModSevenSemidirectUnits).range := by
  let K : Subgroup ZModSevenSemidirectUnits :=
    (SemidirectProduct.inr : (ZMod 7)ˣ →* ZModSevenSemidirectUnits).range
  have hK_le : K ≤ Subgroup.normalizer (P : Set ZModSevenSemidirectUnits) := by
    rintro _ ⟨u, rfl⟩
    rw [show (P : Set ZModSevenSemidirectUnits) = ((P : Subgroup ZModSevenSemidirectUnits) : Set _)
      from rfl, Subgroup.mem_normalizer_iff]
    intro g
    have hcomm : ∀ (v : (ZMod 7)ˣ), ∀ y ∈ K,
        SemidirectProduct.inr v * y * (SemidirectProduct.inr v)⁻¹ = y := by
      rintro v _ ⟨w, rfl⟩
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm v w, mul_inv_cancel_right]
    refine ⟨fun hg ↦ by rwa [hcomm u g (hP_le hg)], fun hg ↦ ?_⟩
    have hconj : (SemidirectProduct.inr u)⁻¹ * (SemidirectProduct.inr u * g *
        (SemidirectProduct.inr u)⁻¹) * SemidirectProduct.inr u = g := by group
    have hmem : (SemidirectProduct.inr u)⁻¹ * (SemidirectProduct.inr u * g *
        (SemidirectProduct.inr u)⁻¹) * SemidirectProduct.inr u ∈ P := by
      have h1 := hcomm u⁻¹ (SemidirectProduct.inr u * g * (SemidirectProduct.inr u)⁻¹) (hP_le hg)
      rw [map_inv, inv_inv] at h1
      rwa [h1]
    rwa [hconj] at hmem
  refine le_antisymm ?_ hK_le
  intro g hg
  have h1 :
      SemidirectProduct.inl g.left ∈ Subgroup.normalizer (P : Set ZModSevenSemidirectUnits) := by
    have hsplit : SemidirectProduct.inl g.left = g * (SemidirectProduct.inr g.right)⁻¹ := by
      calc SemidirectProduct.inl g.left
          = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right *
              (SemidirectProduct.inr g.right)⁻¹ := (mul_inv_cancel_right _ _).symm
        _ = g * (SemidirectProduct.inr g.right)⁻¹ := by
              rw [SemidirectProduct.inl_left_mul_inr_right]
    rw [hsplit]
    exact (Subgroup.normalizer (P : Set ZModSevenSemidirectUnits)).mul_mem hg
      ((Subgroup.normalizer (P : Set ZModSevenSemidirectUnits)).inv_mem (hK_le ⟨g.right, rfl⟩))
  obtain ⟨x, hxP, hx_ne⟩ : ∃ x ∈ (P : Subgroup ZModSevenSemidirectUnits), x ≠ 1 := by
    by_contra hall; push Not at hall; exact hP_ne_bot (eq_bot_iff.mpr hall)
  obtain ⟨u, rfl⟩ := hP_le hxP
  have hu_ne : u ≠ 1 := fun h ↦ hx_ne (by rw [h, map_one])
  have hconjP : SemidirectProduct.inl g.left * SemidirectProduct.inr u *
      (SemidirectProduct.inl g.left)⁻¹ ∈ P :=
    (Subgroup.mem_normalizer_iff.mp h1 (SemidirectProduct.inr u)).mp hxP
  obtain ⟨w, hw⟩ := hP_le hconjP
  have hleft := congrArg SemidirectProduct.left hw
  have hleft_eq : (1 : Multiplicative (ZMod 7)) =
      g.left * zmodSevenUnitsAction u (g.left)⁻¹ := by
    simpa [SemidirectProduct.mul_left, SemidirectProduct.inv_left] using hleft
  have hadd := congrArg Multiplicative.toAdd hleft_eq
  have hsub : Multiplicative.toAdd g.left + (u : ZMod 7) * -(Multiplicative.toAdd g.left) = 0 := by
    simpa [zmodSevenUnitsAction] using hadd.symm
  have hv0 : Multiplicative.toAdd g.left = 0 := by
    have hfac : (1 - (u : ZMod 7)) * Multiplicative.toAdd g.left = 0 := by
      rw [sub_mul, one_mul, sub_eq_add_neg, ← mul_neg]; exact hsub
    have h1u : (1 - (u : ZMod 7)) ≠ 0 := fun h0 ↦ hu_ne (Units.ext (sub_eq_zero.mp h0).symm)
    have hdec : ∀ a b : ZMod 7, a * b = 0 → a ≠ 0 → b = 0 := by decide
    exact hdec (1 - (u : ZMod 7)) (Multiplicative.toAdd g.left) hfac h1u
  have hg_left : g.left = 1 := Multiplicative.toAdd.injective (by simpa using hv0)
  refine ⟨g.right, ?_⟩
  calc SemidirectProduct.inr g.right
      = SemidirectProduct.inl 1 * SemidirectProduct.inr g.right := by rw [map_one, one_mul]
    _ = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by rw [hg_left]
    _ = g := SemidirectProduct.inl_left_mul_inr_right g

/-- Three-prime sharpness counterexample: `ZMod 7 ⋊ (ZMod 7)ˣ` (of order `42 = 2 * 3 * 7`) does
not act transitively on `Group.DistinctSylowProduct ZModSevenSemidirectUnits`. -/
theorem Group.not_isPretransitive_distinctSylowProduct_zmodSevenSemidirectUnits :
    ¬ MulAction.IsPretransitive ZModSevenSemidirectUnits
      (Group.DistinctSylowProduct ZModSevenSemidirectUnits) := by
  have : Finite ZModSevenSemidirectUnits := finite_zmodSevenSemidirectUnits
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let K : Subgroup ZModSevenSemidirectUnits :=
    (SemidirectProduct.inr : (ZMod 7)ˣ →* ZModSevenSemidirectUnits).range
  have hK_card : Nat.card K = 6 := by
    rw [Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).symm.toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have h42_2 : (42 : ℕ).factorization 2 = 1 := by
    rw [show (42 : ℕ) = 2 * (3 * 7) from rfl, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
      Nat.Prime.factorization (by decide : Nat.Prime 7)]; simp
  have h42_3 : (42 : ℕ).factorization 3 = 1 := by
    rw [show (42 : ℕ) = 2 * (3 * 7) from rfl, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
      Nat.Prime.factorization (by decide : Nat.Prime 7)]; simp
  obtain ⟨P₂K, hP₂K_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) 2 (n := 1)
    (by rw [pow_one, hK_card]; decide)
  obtain ⟨P₃K, hP₃K_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) 3 (n := 1)
    (by rw [pow_one, hK_card]; decide)
  let P₂ : Sylow 2 ZModSevenSemidirectUnits :=
    Sylow.ofCard (P₂K.map K.subtype) <| by
      rw [Subgroup.card_map_of_injective K.subtype_injective, hP₂K_card,
        Group.natCard_zmodSevenSemidirectUnits, h42_2]
  let P₃ : Sylow 3 ZModSevenSemidirectUnits :=
    Sylow.ofCard (P₃K.map K.subtype) <| by
      rw [Subgroup.card_map_of_injective K.subtype_injective, hP₃K_card,
        Group.natCard_zmodSevenSemidirectUnits, h42_3]
  have hP₂_le : (P₂ : Subgroup ZModSevenSemidirectUnits) ≤ K := Subgroup.map_subtype_le P₂K
  have hP₃_le : (P₃ : Subgroup ZModSevenSemidirectUnits) ≤ K := Subgroup.map_subtype_le P₃K
  have hP₂_ne_bot : (P₂ : Subgroup ZModSevenSemidirectUnits) ≠ ⊥ := by
    intro hbot
    have hc : Nat.card (P₂ : Subgroup ZModSevenSemidirectUnits) = 2 := by
      change Nat.card (P₂K.map K.subtype) = 2
      rw [Subgroup.card_map_of_injective K.subtype_injective, hP₂K_card, pow_one]
    rw [hbot, Subgroup.card_bot] at hc; omega
  have hP₃_ne_bot : (P₃ : Subgroup ZModSevenSemidirectUnits) ≠ ⊥ := by
    intro hbot
    have hc : Nat.card (P₃ : Subgroup ZModSevenSemidirectUnits) = 3 := by
      change Nat.card (P₃K.map K.subtype) = 3
      rw [Subgroup.card_map_of_injective K.subtype_injective, hP₃K_card, pow_one]
    rw [hbot, Subgroup.card_bot] at hc; omega
  have hN₂ : Subgroup.normalizer (P₂ : Set ZModSevenSemidirectUnits) = K :=
    normalizer_sylow_le_inr_zmodSeven hP₂_le hP₂_ne_bot
  have hN₃ : Subgroup.normalizer (P₃ : Set ZModSevenSemidirectUnits) = K :=
    normalizer_sylow_le_inr_zmodSeven hP₃_le hP₃_ne_bot
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hc : Nat.card K = Nat.card ZModSevenSemidirectUnits := by
      rw [htop, Subgroup.card_top]
    rw [hK_card, Group.natCard_zmodSevenSemidirectUnits] at hc; omega
  have hP₂_not_norm : ¬ (P₂ : Subgroup ZModSevenSemidirectUnits).Normal := fun hN ↦
    hK_ne_top (hN₂.symm.trans (Subgroup.normalizer_eq_top_iff.mpr hN))
  have hP₃_not_norm : ¬ (P₃ : Subgroup ZModSevenSemidirectUnits).Normal := fun hN ↦
    hK_ne_top (hN₃.symm.trans (Subgroup.normalizer_eq_top_iff.mpr hN))
  have h2_mem : 2 ∈ Group.nonNormalSylowPrimes ZModSevenSemidirectUnits :=
    ⟨Nat.prime_two, P₂, hP₂_not_norm⟩
  have h3_mem : 3 ∈ Group.nonNormalSylowPrimes ZModSevenSemidirectUnits :=
    ⟨Nat.prime_three, P₃, hP₃_not_norm⟩
  intro htrans
  classical
  obtain ⟨D₀⟩ := Group.instNonemptyDistinctSylowProduct (G := ZModSevenSemidirectUnits)
  let v : ZModSevenSemidirectUnits := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))
  have hv_not_K : v ∉ K := by
    rintro ⟨u, hu⟩
    have h1 := congrArg (fun z ↦ Multiplicative.toAdd z.left) hu
    change (0 : ZMod 7) = 1 at h1
    exact zero_ne_one h1
  let A : Group.DistinctSylowProduct ZModSevenSemidirectUnits := fun r ↦
    if h2 : r.1 = 2 then h2 ▸ P₂ else if h3 : r.1 = 3 then h3 ▸ P₃ else D₀ r
  let B : Group.DistinctSylowProduct ZModSevenSemidirectUnits := fun r ↦
    if h2 : r.1 = 2 then h2 ▸ P₂ else if h3 : r.1 = 3 then h3 ▸ (v • P₃) else D₀ r
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ZModSevenSemidirectUnits A B
  have hg₂ : g • P₂ = P₂ := by
    have h := congrFun hg ⟨2, h2_mem⟩
    rw [Group.distinctSylowProduct_smul_apply] at h
    simpa [A, B] using h
  have hg₃ : g • P₃ = v • P₃ := by
    have h := congrFun hg ⟨3, h3_mem⟩
    rw [Group.distinctSylowProduct_smul_apply] at h
    simpa [A, B] using h
  have hg_K : g ∈ K := hN₂ ▸ Sylow.smul_eq_iff_mem_normalizer.mp hg₂
  have hg₃' : g • P₃ = P₃ := Sylow.smul_eq_iff_mem_normalizer.mpr (hN₃.symm ▸ hg_K)
  have hv_fix : v • P₃ = P₃ := hg₃.symm.trans hg₃'
  exact hv_not_K (hN₃ ▸ Sylow.smul_eq_iff_mem_normalizer.mp hv_fix)

end TwoPrimes

/-! ### 3. Non-covering by Sylow normalizers for distinct primes and sharpness -/

section NormalizerUnion

private lemma nat_le_max_of_injective_prime {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ι → ℕ} (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    ∃ i₀ ∈ s, s.card ≤ p i₀ := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image p hs
  refine ⟨i₀, hi₀, ?_⟩
  have hsub : s.image p ⊆ Finset.Icc 2 (p i₀) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨(hp j).two_le, hmax j hj⟩
  have hcard1 : s.card = (s.image p).card := (Finset.card_image_of_injective s hp_inj).symm
  have hcard2 : (s.image p).card ≤ (Finset.Icc 2 (p i₀)).card := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard2
  have h2 : 2 ≤ p i₀ := (hp i₀).two_le
  omega

private lemma normalizer_map_quotient_ge {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    let π := QuotientGroup.mk' K
    let Pbar : Sylow p (G ⧸ K) := P.mapSurjective (QuotientGroup.mk'_surjective K)
    (Subgroup.normalizer (P : Set G)).map π ≤ Subgroup.normalizer (Pbar : Set (G ⧸ K)) := by
  intro π Pbar y hy
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
  rw [show (Pbar : Set (G ⧸ K)) = ((Pbar : Subgroup (G ⧸ K)) : Set (G ⧸ K)) from rfl,
    Subgroup.mem_normalizer_iff]
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
  change π x ∈ (P : Subgroup G).map π ↔ π g * π x * (π g)⁻¹ ∈ (P : Subgroup G).map π
  rw [← map_inv, ← map_mul, ← map_mul]
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨g * a * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg a).mp ha, ?_⟩
    rw [map_mul, map_mul, map_inv, hax, map_mul, map_mul, map_inv]
  · rintro ⟨a, ha, hax⟩
    refine ⟨g⁻¹ * a * g, ?_, ?_⟩
    · have h1 := (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * a * g)).mpr
      have hconj : g * (g⁻¹ * a * g) * g⁻¹ = a := by group
      exact h1 (hconj.symm ▸ ha)
    · rw [map_mul, map_mul, map_inv, hax, map_mul, map_mul, map_inv]
      group

private lemma not_normal_mapSurjective_quotient_of_le_normalizer {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hnn : ¬ (P : Subgroup G).Normal) (hK : K ≤ Subgroup.normalizer (P : Set G)) :
    ¬ ((P.mapSurjective (QuotientGroup.mk'_surjective K) : Sylow p (G ⧸ K)) :
      Subgroup (G ⧸ K)).Normal := by
  intro hbar_norm
  let π := QuotientGroup.mk' K
  let N : Subgroup G := K ⊔ (P : Subgroup G)
  have hN_eq : N = ((P : Subgroup G).map π).comap π := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hN_norm : N.Normal := by
    rw [hN_eq]
    exact Subgroup.Normal.comap hbar_norm π
  have hfrat : Subgroup.normalizer (P : Set G) ⊔ N = ⊤ :=
    P.normalizer_sup_eq_top' le_sup_right
  have hN_le : N ≤ Subgroup.normalizer (P : Set G) :=
    sup_le hK Subgroup.le_normalizer
  have htop : Subgroup.normalizer (P : Set G) = ⊤ := by
    rw [← sup_of_le_left hN_le, hfrat]
  exact hnn (Subgroup.normalizer_eq_top_iff.mp htop)

private lemma iUnion_normalizer_ne_univ_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ n →
      ∀ (ι : Type*) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
        ∀ (P : ∀ i, Sylow (p i) G), (∀ i, ¬ (P i : Subgroup G).Normal) →
          (⋃ i : ι, (Subgroup.normalizer (P i : Set G) : Set G)) ≠ Set.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcardG ι _ p hp_inj hp P hnn hcov
    classical
    have : Fintype ι := Fintype.ofFinite ι
    have hcov_fin : ⋃ i ∈ (Finset.univ : Finset ι),
        (1 : G) • (Subgroup.normalizer (P i : Set G) : Set G) = Set.univ := by
      simpa only [Finset.mem_univ, Set.iUnion_true, one_smul] using hcov
    obtain ⟨s, -, hs_irr⟩ := Subgroup.exists_subset_isIrredundantLeftCosetCover hcov_fin
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have huniv := (Subgroup.isIrredundantLeftCosetCover_iff.mp hs_irr).1
      rw [hempty] at huniv
      have h1 : (1 : G) ∈ (⋃ i ∈ (∅ : Finset ι),
          (1 : G) • (Subgroup.normalizer (P i : Set G) : Set G)) := huniv ▸ Set.mem_univ 1
      simp at h1
    obtain ⟨i₀, hi₀, hs_le_q⟩ := nat_le_max_of_injective_prime hs_ne hp_inj hp
    let q : ℕ := p i₀
    have hq : q.Prime := hp i₀
    have : Fact q.Prime := ⟨hq⟩
    let Q : Sylow q G := P i₀
    have hQ_ne_bot : (Q : Subgroup G) ≠ ⊥ := fun hbot ↦
      hnn i₀ (hbot ▸ inferInstance)
    let K : Subgroup G := Subgroup.closure {x : G | ∃ k : ℕ, x ^ q ^ k = 1}
    have hK_norm : K.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with ⟨k, hk⟩
        refine Subgroup.subset_closure ⟨k, ?_⟩
        rw [conj_pow, hk, mul_one, mul_inv_cancel]
      | one => simp
      | mul a b _ _ ha hb =>
        rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
        exact K.mul_mem ha hb
      | inv a _ ha =>
        rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
        exact K.inv_mem ha
    have hK_le : K ≤ ⨅ i ∈ s, Subgroup.normalizer (P i : Set G) := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.mem_biInf_of_isIrredundantLeftCosetCover_one hs_irr hq hs_le_q hx
    have hQ_le_K : (Q : Subgroup G) ≤ K := fun x hx ↦ by
      obtain ⟨k, hk⟩ := Q.isPGroup ⟨x, hx⟩
      exact Subgroup.subset_closure ⟨k, congrArg Subtype.val hk⟩
    have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ hQ_ne_bot (eq_bot_iff.mpr (hbot ▸ hQ_le_K))
    have hcard_K_gt : 1 < Nat.card K := by
      have hpos : 0 < Nat.card K := Nat.card_pos
      have hne1 : Nat.card K ≠ 1 := fun h1 ↦ hK_ne_bot (Subgroup.card_eq_one.mp h1)
      omega
    have hcard_quot_lt : Nat.card (G ⧸ K) < n := by
      have hmul : Nat.card (G ⧸ K) * Nat.card K = Nat.card G := by
        rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
      have hq_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
      have hlt : Nat.card (G ⧸ K) < Nat.card G := by
        calc Nat.card (G ⧸ K) = Nat.card (G ⧸ K) * 1 := (mul_one _).symm
          _ < Nat.card (G ⧸ K) * Nat.card K := Nat.mul_lt_mul_of_pos_left hcard_K_gt hq_pos
          _ = Nat.card G := hmul
      exact lt_of_lt_of_le hlt hcardG
    let π := QuotientGroup.mk' K
    let p' : s → ℕ := fun i ↦ p i.1
    have hp'_inj : Function.Injective p' := fun a b hab ↦ Subtype.ext (hp_inj hab)
    have hp' : ∀ i : s, (p' i).Prime := fun i ↦ hp i.1
    let Pbar : ∀ i : s, Sylow (p' i) (G ⧸ K) := fun i ↦
      have : Fact (p' i).Prime := ⟨hp' i⟩
      (P i.1).mapSurjective (QuotientGroup.mk'_surjective K)
    have hnn_bar : ∀ i : s, ¬ (Pbar i : Subgroup (G ⧸ K)).Normal := fun i ↦ by
      have : Fact (p i.1).Prime := ⟨hp i.1⟩
      have hK_le_i : K ≤ Subgroup.normalizer (P i.1 : Set G) :=
        hK_le.trans (biInf_le (fun j ↦ Subgroup.normalizer (P j : Set G)) i.2)
      exact not_normal_mapSurjective_quotient_of_le_normalizer K (P i.1) (hnn i.1) hK_le_i
    have hcov_bar : (⋃ i : s, (Subgroup.normalizer (Pbar i : Set (G ⧸ K)) : Set (G ⧸ K))) =
        Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      have hg_cov := (Subgroup.isIrredundantLeftCosetCover_iff.mp hs_irr).1
      have hg_mem : g ∈ ⋃ i ∈ s, (1 : G) • (Subgroup.normalizer (P i : Set G) : Set G) :=
        hg_cov ▸ Set.mem_univ g
      simp only [Set.mem_iUnion, one_smul, SetLike.mem_coe] at hg_mem
      obtain ⟨i, hi, hgi⟩ := hg_mem
      have : Fact (p i).Prime := ⟨hp i⟩
      refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
      exact normalizer_map_quotient_ge K (P i) ⟨g, hgi, rfl⟩
    exact ih (Nat.card (G ⧸ K)) hcard_quot_lt (G ⧸ K) le_rfl s p' hp'_inj hp' Pbar hnn_bar hcov_bar

/-- A finite group cannot be covered by normalizers of non-normal Sylow subgroups for distinct
primes. -/
theorem Sylow.iUnion_normalizer_ne_univ {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Finite ι] (p : ι → ℕ) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G) (hnn : ∀ i, ¬ (P i : Subgroup G).Normal) :
    (⋃ i : ι, (Subgroup.normalizer (P i : Set G) : Set G)) ≠ Set.univ :=
  iUnion_normalizer_ne_univ_aux (Nat.card G) G le_rfl ι p hp_inj hp P hnn

/-- Equivalent simultaneous-movement form of `Sylow.iUnion_normalizer_ne_univ`: given non-normal
Sylow subgroups `P i` for distinct primes `p i` in a finite group `G`, there exists `x : G`
such that `x • P i ≠ P i` for every `i`. -/
theorem Sylow.exists_smul_ne_of_not_normal {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Finite ι] (p : ι → ℕ) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G) (hnn : ∀ i, ¬ (P i : Subgroup G).Normal) :
    ∃ x : G, ∀ i : ι, x • P i ≠ P i := by
  have hne := Sylow.iUnion_normalizer_ne_univ p hp_inj hp P hnn
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
  refine ⟨x, fun i hfix ↦ hx ?_⟩
  exact Set.mem_iUnion.mpr ⟨i, Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩

private lemma card_perm_fin_four : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

private lemma sylow_not_normal_perm_fin_four_two (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hN
  have hcardP : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, card_perm_fin_four,
      show (24 : ℕ) = 2 ^ 3 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization Nat.prime_three]; simp
  have hmem_all : ∀ x : Equiv.Perm (Fin 4), x ^ 2 = 1 → x ∈ P := fun x hx ↦ by
    have hxp : IsPGroup 2 (Subgroup.zpowers x) := by
      refine IsPGroup.of_card (n := if x = 1 then 0 else 1) ?_
      rw [Nat.card_zpowers]
      split_ifs with hx1
      · rw [hx1, orderOf_one, pow_zero]
      · have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx
        have hne1 : orderOf x ≠ 1 := fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact absurd h1 hne1
        · rw [h2, pow_one]
    obtain ⟨Q, hQ⟩ := hxp.exists_le_sylow
    have hQP : Q = P := by
      have : Unique (Sylow 2 (Equiv.Perm (Fin 4))) := Sylow.unique_of_normal P hN
      exact Subsingleton.elim Q P
    exact hQP ▸ hQ (Subgroup.mem_zpowers x)
  let s : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun x ↦ x ^ 2 = 1
  have hs_card : s.card = 10 := by decide
  have hle : s.card ≤ Nat.card P := by
    classical
    rw [Nat.card_eq_fintype_card]
    have hsub : s ⊆ Finset.univ.filter fun x ↦ x ∈ (P : Subgroup (Equiv.Perm (Fin 4))) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem_all x (Finset.mem_filter.mp hx).2⟩
    calc s.card ≤ (Finset.univ.filter fun x ↦ x ∈ (P : Subgroup (Equiv.Perm (Fin 4)))).card :=
          Finset.card_le_card hsub
      _ = Fintype.card P := (Fintype.card_subtype _).symm
  omega

private lemma sylow_not_normal_perm_fin_four_three (P : Sylow 3 (Equiv.Perm (Fin 4))) :
    ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hN
  have hcardP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, card_perm_fin_four,
      show (24 : ℕ) = 2 ^ 3 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization Nat.prime_three]; simp
  have hmem_all : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ∈ P := fun x hx ↦ by
    have hxp : IsPGroup 3 (Subgroup.zpowers x) := by
      refine IsPGroup.of_card (n := if x = 1 then 0 else 1) ?_
      rw [Nat.card_zpowers]
      split_ifs with hx1
      · rw [hx1, orderOf_one, pow_zero]
      · have hdvd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx
        have hne1 : orderOf x ≠ 1 := fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exact absurd h1 hne1
        · rw [h3, pow_one]
    obtain ⟨Q, hQ⟩ := hxp.exists_le_sylow
    have hQP : Q = P := by
      have : Unique (Sylow 3 (Equiv.Perm (Fin 4))) := Sylow.unique_of_normal P hN
      exact Subsingleton.elim Q P
    exact hQP ▸ hQ (Subgroup.mem_zpowers x)
  let s : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun x ↦ x ^ 3 = 1
  have hs_card : s.card = 9 := by decide
  have hle : s.card ≤ Nat.card P := by
    classical
    rw [Nat.card_eq_fintype_card]
    have hsub : s ⊆ Finset.univ.filter fun x ↦ x ∈ (P : Subgroup (Equiv.Perm (Fin 4))) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem_all x (Finset.mem_filter.mp hx).2⟩
    calc s.card ≤ (Finset.univ.filter fun x ↦ x ∈ (P : Subgroup (Equiv.Perm (Fin 4)))).card :=
          Finset.card_le_card hsub
      _ = Fintype.card P := (Fintype.card_subtype _).symm
  omega

/-- Sharpness witness for `Sylow.iUnion_normalizer_ne_univ`: `Equiv.Perm (Fin 4)` is covered by
the union of the normalizers of all its non-normal Sylow subgroups, demonstrating that the
hypothesis that the primes are distinct cannot be dropped. -/
theorem Sylow.iUnion_normalizer_perm_fin_four_eq_univ :
    (⋃ (p : ℕ) (P : Sylow p (Equiv.Perm (Fin 4)))
      (_ : ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal),
      (Subgroup.normalizer (P : Set (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4)))) =
    Set.univ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  have hcases : g ^ 4 = 1 ∨ g ^ 3 = 1 := by revert g; decide
  rcases hcases with hg4 | hg3
  · have hgp : IsPGroup 2 (Subgroup.zpowers g) := by
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show orderOf g ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one hg4)
      exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
    obtain ⟨P, hP⟩ := hgp.exists_le_sylow
    refine Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨P,
      Set.mem_iUnion.mpr ⟨sylow_not_normal_perm_fin_four_two P, ?_⟩⟩⟩
    exact Subgroup.le_normalizer (hP (Subgroup.mem_zpowers g))
  · have hgp : IsPGroup 3 (Subgroup.zpowers g) := by
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
        (show orderOf g ∣ 3 ^ 1 from orderOf_dvd_of_pow_eq_one (by simpa using hg3))
      exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
    obtain ⟨P, hP⟩ := hgp.exists_le_sylow
    refine Set.mem_iUnion.mpr ⟨3, Set.mem_iUnion.mpr ⟨P,
      Set.mem_iUnion.mpr ⟨sylow_not_normal_perm_fin_four_three P, ?_⟩⟩⟩
    exact Subgroup.le_normalizer (hP (Subgroup.mem_zpowers g))

end NormalizerUnion

/-! ### 4. Core-intersection synchronization under index bound -/

section CoreIntersectionCorollary

/-- If `P i` are Sylow `p i`-subgroups of a finite group `G` for distinct primes `p i` such that
`|P i : O_{p i}(G)| ≤ p i` for every `i`, then there exists `x : G` such that
`P i ⊓ (x • P i) = O_{p i}(G)` for all `i`. -/
theorem Sylow.exists_conj_inf_eq_pCore_of_index_pCore_le_prime {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Finite ι] (p : ι → ℕ) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G)
    (hidx : ∀ i, ((Subgroup.pCore (p i) G).subgroupOf (P i : Subgroup G)).index ≤ p i) :
    ∃ x : G, ∀ i : ι,
      (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) = Subgroup.pCore (p i) G := by
  let κ := {i : ι // ¬ (P i : Subgroup G).Normal}
  obtain ⟨x, hx⟩ := Sylow.exists_smul_ne_of_not_normal (G := G) (ι := κ)
    (fun j ↦ p j.1) (fun a b h ↦ Subtype.ext (hp_inj h)) (fun j ↦ hp j.1)
    (fun j ↦ P j.1) (fun j ↦ j.2)
  refine ⟨x, fun i ↦ ?_⟩
  have : Fact (p i).Prime := ⟨hp i⟩
  by_cases hnorm : (P i : Subgroup G).Normal
  · rw [Sylow.smul_eq_of_normal, inf_idem]
    exact le_antisymm (Subgroup.le_pCore_of_normal_of_isPGroup (P i).isPGroup)
      (by rw [Subgroup.pCore_eq_iInf_sylow]; exact iInf_le _ (P i))
  · have hne : x • P i ≠ P i := hx ⟨i, hnorm⟩
    let O : Subgroup G := Subgroup.pCore (p i) G
    let I : Subgroup G := (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G)
    have hO_le_P : O ≤ (P i : Subgroup G) := by
      change Subgroup.pCore (p i) G ≤ (P i : Subgroup G)
      rw [Subgroup.pCore_eq_iInf_sylow]; exact iInf_le _ (P i)
    have hO_le_xP : O ≤ ((x • P i : Sylow (p i) G) : Subgroup G) := by
      change Subgroup.pCore (p i) G ≤ ((x • P i : Sylow (p i) G) : Subgroup G)
      rw [Subgroup.pCore_eq_iInf_sylow]; exact iInf_le _ (x • P i)
    have hO_le_I : O ≤ I := le_inf hO_le_P hO_le_xP
    have hI_lt_P : I < (P i : Subgroup G) := by
      refine lt_of_le_of_ne inf_le_left fun hEq ↦ hne ?_
      have hP_le_xP : (P i : Subgroup G) ≤ ((x • P i : Sylow (p i) G) : Subgroup G) :=
        hEq ▸ inf_le_right
      have hcard_eq : Nat.card ((x • P i : Sylow (p i) G) : Subgroup G) =
          Nat.card (P i : Subgroup G) := by
        rw [(x • P i).card_eq_multiplicity, (P i).card_eq_multiplicity]
      exact Sylow.ext (Subgroup.eq_of_le_of_card_ge hP_le_xP hcard_eq.le).symm
    have hcard_I_lt : Nat.card I < Nat.card (P i : Subgroup G) :=
      Subgroup.card_lt_of_lt hI_lt_P
    have hcard_O_mul : (O.subgroupOf (P i : Subgroup G)).index * Nat.card O =
        Nat.card (P i : Subgroup G) := by
      have h1 := (O.subgroupOf (P i : Subgroup G)).index_mul_card
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hO_le_P).toEquiv] at h1
    have hcard_O_dvd_I : Nat.card O ∣ Nat.card I := Subgroup.card_dvd_of_le hO_le_I
    have hcard_I_dvd_P : Nat.card I ∣ Nat.card (P i : Subgroup G) :=
      Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨a, ha⟩ := hcard_O_dvd_I
    obtain ⟨b, hb⟩ := hcard_I_dvd_P
    have hO_pos : 0 < Nat.card O := Nat.card_pos
    have ha_pos : 0 < a := by
      by_contra h0; rw [show a = 0 by omega, mul_zero] at ha
      exact Nat.card_pos.ne' ha
    have hb_gt1 : 1 < b := by
      by_contra h1
      have hb0 : b = 0 ∨ b = 1 := by omega
      rcases hb0 with rfl | rfl
      · rw [mul_zero] at hb; exact Nat.card_pos.ne' hb
      · rw [mul_one] at hb; omega
    have hab_eq : (O.subgroupOf (P i : Subgroup G)).index = a * b := by
      have hmul : (O.subgroupOf (P i : Subgroup G)).index * Nat.card O =
          (a * b) * Nat.card O := by
        rw [hcard_O_mul, hb, ha]; ring
      exact Nat.eq_of_mul_eq_mul_right hO_pos hmul
    have hidx_le : a * b ≤ p i := hab_eq ▸ hidx i
    have hP_card_pow : ∃ m, Nat.card (P i : Subgroup G) = p i ^ m :=
      IsPGroup.iff_card.mp (P i).isPGroup
    have hidx_dvd_pow : (O.subgroupOf (P i : Subgroup G)).index ∣ Nat.card (P i : Subgroup G) :=
      ⟨Nat.card O, hcard_O_mul.symm⟩
    obtain ⟨m, hm⟩ := hP_card_pow
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (hp i)).mp (hm ▸ hidx_dvd_pow)
    have hab_pow : a * b = p i ^ k := hab_eq.symm.trans hk
    have ha1 : a = 1 := by
      have hb_dvd : b ∣ p i ^ k := ⟨a, by rw [mul_comm, hab_pow]⟩
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow (hp i)).mp hb_dvd
      have hr_pos : 1 ≤ r := by
        by_contra hr0; rw [show r = 0 by omega, pow_zero] at hr; omega
      have hb_ge_p : p i ≤ b := by
        rw [hr]; exact le_trans (by rw [pow_one]) (Nat.pow_le_pow_right (hp i).pos hr_pos)
      have ha_le1 : a ≤ 1 := by
        by_contra ha2
        have hlt : p i < a * b := by
          calc p i = 1 * p i := (one_mul _).symm
            _ < a * p i := Nat.mul_lt_mul_of_pos_right (by omega) (hp i).pos
            _ ≤ a * b := Nat.mul_le_mul_left a hb_ge_p
        omega
      omega
    have hcard_eq : Nat.card I = Nat.card O := by rw [ha, ha1, mul_one]
    exact (Subgroup.eq_of_le_of_card_ge hO_le_I hcard_eq.le).symm

end CoreIntersectionCorollary

end Papers.arxiv_2505_21222
