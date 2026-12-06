module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_08495.TilingDefs

/-!
# Group-Ring and Partition Characterizations for `𝓑(n, 2, k₁, k₂)`

This module establishes the group-ring and disjoint-partition characterizations from
`arXiv:2505.08495v1` for lattice tilings of `ℤⁿ` by two-coordinate limited-magnitude error balls
`𝓑(n, 2, k₁, k₂)` under standard Lean axioms, together with basic cardinality and injectivity
properties of `IsBallTilingSet` and a concrete non-degenerate tiling witness in
`Multiplicative (ZMod 16)`.

## Main declarations

* `Papers.arxiv_2505_08495.ballGroupRingElem`: the group-ring element characterizing
  `𝓑(n, 2, k₁, k₂)`.
* `Papers.arxiv_2505_08495.IsBallTilingSet`: disjoint-partition predicate characterizing
  lattice tilings by `𝓑(n, 2, k₁, k₂)`.
* `Papers.arxiv_2505_08495.hasLatticeTiling_errorBall_two_iff_groupRing`,
  `Papers.arxiv_2505_08495.hasLatticeTiling_errorBall_two_iff_isBallTilingSet`: equivalences
  between lattice tilings by `𝓑(n, 2, k₁, k₂)`, the group-ring identity, and `IsBallTilingSet`.
* `Papers.arxiv_2505_08495.zmod16TilingSet`, `Papers.arxiv_2505_08495.isBallTilingSet_zmod16`,
  `Papers.arxiv_2505_08495.hasLatticeTiling_errorBall_two_two_one`: concrete non-degenerate
  lattice tiling witness for `𝓑(2, 2, 2, 1)` via `Multiplicative (ZMod 16)`.

## Source correspondence

* Section 2, `\label{main}` (`L148–159`): `ballGroupRingElem`, `IsBallTilingSet`,
  `hasLatticeTiling_errorBall_two_iff_groupRing`,
  `hasLatticeTiling_errorBall_two_iff_isBallTilingSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Group-ring and partition characterizations for `𝓑(n, 2, k₁, k₂)` -/

/-- The group ring element
`1 + ∑_{i=1}^n ∑_{j ∈ I} t_i^j + ∑_{1 ≤ i < j ≤ n} (∑_{k ∈ I} t_i^k)(∑_{l ∈ I} t_j^l)`
in `MonoidAlgebra ℤ G`, where `I = [-k₂, k₁]^*`. -/
noncomputable def ballGroupRingElem {G : Type*} [CommGroup G] {n : ℕ} (t : Fin n → G)
    (k₁ k₂ : ℕ) : MonoidAlgebra ℤ G :=
  1 +
    (∑ i : Fin n, ∑ j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), MonoidAlgebra.single (t i ^ j) 1) +
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (∑ k ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), MonoidAlgebra.single (t p.1 ^ k) 1) *
        (∑ l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), MonoidAlgebra.single (t p.2 ^ l) 1)

theorem ballGroupRingElem_def {G : Type*} [CommGroup G] {n : ℕ} (t : Fin n → G) (k₁ k₂ : ℕ) :
    ballGroupRingElem t k₁ k₂ =
      1 +
        (∑ i : Fin n, ∑ j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
          MonoidAlgebra.single (t i ^ j) 1) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (∑ k ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), MonoidAlgebra.single (t p.1 ^ k) 1) *
            (∑ l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), MonoidAlgebra.single (t p.2 ^ l) 1) :=
  rfl

/-- `IsBallTilingSet k₁ k₂ T` states that `G` is a finite commutative group of order
`1 + |T| (k₁ + k₂) + (|T|.choose 2) (k₁ + k₂)^2` partitioned into `{1}`, the power sets `T^{(i)}`
for `i ∈ [-k₂, k₁]^*`, and the distinct-pair power product sets `S(i, j)` for
`i, j ∈ [-k₂, k₁]^*` with `i ≤ j`. -/
def IsBallTilingSet (k₁ k₂ : ℕ) {G : Type*} [CommGroup G] (T : Set G) : Prop :=
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  Finite G ∧
    Nat.card G = 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2 ∧
    (∀ i ∈ I, (1 : G) ∉ powerSet T i) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≤ j → (1 : G) ∉ pairPowerSet T i j) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (powerSet T i) (powerSet T j)) ∧
    (∀ l ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≤ j → Disjoint (powerSet T l) (pairPowerSet T i j)) ∧
    (∀ i₁ ∈ I, ∀ j₁ ∈ I, i₁ ≤ j₁ → ∀ i₂ ∈ I, ∀ j₂ ∈ I, i₂ ≤ j₂ →
      (i₁, j₁) ≠ (i₂, j₂) → Disjoint (pairPowerSet T i₁ j₁) (pairPowerSet T i₂ j₂)) ∧
    ({1} : Set G) ∪ (⋃ i ∈ I, powerSet T i) ∪
      (⋃ i ∈ I, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j) = Set.univ

theorem isBallTilingSet_def (k₁ k₂ : ℕ) {G : Type*} [CommGroup G] (T : Set G) :
    IsBallTilingSet k₁ k₂ T ↔
      let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
      Finite G ∧
        Nat.card G = 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2 ∧
        (∀ i ∈ I, (1 : G) ∉ powerSet T i) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≤ j → (1 : G) ∉ pairPowerSet T i j) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (powerSet T i) (powerSet T j)) ∧
        (∀ l ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≤ j → Disjoint (powerSet T l) (pairPowerSet T i j)) ∧
        (∀ i₁ ∈ I, ∀ j₁ ∈ I, i₁ ≤ j₁ → ∀ i₂ ∈ I, ∀ j₂ ∈ I, i₂ ≤ j₂ →
          (i₁, j₁) ≠ (i₂, j₂) → Disjoint (pairPowerSet T i₁ j₁) (pairPowerSet T i₂ j₂)) ∧
        ({1} : Set G) ∪ (⋃ i ∈ I, powerSet T i) ∪
          (⋃ i ∈ I, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j) = Set.univ :=
  Iff.rfl

@[simp, grind =]
theorem isBallTilingSet_iff {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G} :
    IsBallTilingSet k₁ k₂ T ↔
      let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
      Finite G ∧
        Nat.card G = 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2 ∧
        (∀ i ∈ I, (1 : G) ∉ powerSet T i) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≤ j → (1 : G) ∉ pairPowerSet T i j) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (powerSet T i) (powerSet T j)) ∧
        (∀ l ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≤ j → Disjoint (powerSet T l) (pairPowerSet T i j)) ∧
        (∀ i₁ ∈ I, ∀ j₁ ∈ I, i₁ ≤ j₁ → ∀ i₂ ∈ I, ∀ j₂ ∈ I, i₂ ≤ j₂ →
          (i₁, j₁) ≠ (i₂, j₂) → Disjoint (pairPowerSet T i₁ j₁) (pairPowerSet T i₂ j₂)) ∧
        ({1} : Set G) ∪ (⋃ i ∈ I, powerSet T i) ∪
          (⋃ i ∈ I, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j) = Set.univ :=
  Iff.rfl

/-! #### Internal bridge between `errorBallFinset`, `ballGroupRingElem`, and `IsBallTilingSet` -/

private def evalHom {G : Type*} [CommGroup G] {n : ℕ} (t : Fin n → G) :
    Multiplicative (Fin n → ℤ) →* G where
  toFun x := ∏ i : Fin n, t i ^ (Multiplicative.toAdd x i)
  map_one' := by simp
  map_mul' x y := by
    change (∏ i : Fin n, t i ^ ((x.toAdd + y.toAdd) i)) =
      (∏ i : Fin n, t i ^ (x.toAdd i)) * ∏ i : Fin n, t i ^ (y.toAdd i)
    simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

private theorem evalHom_single {G : Type*} [CommGroup G] {n : ℕ} (t : Fin n → G)
    (i : Fin n) (x : ℤ) :
    evalHom t (Multiplicative.ofAdd (Pi.single i x)) = t i ^ x := by
  simp only [evalHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem hom_eq_evalHom {G : Type*} [CommGroup G] {n : ℕ}
    (φ : Multiplicative (Fin n → ℤ) →* G) (a : Fin n → ℤ) :
    φ (Multiplicative.ofAdd a) =
      evalHom (fun i ↦ φ (Multiplicative.ofAdd (Pi.single i 1))) (Multiplicative.ofAdd a) := by
  have ha : a = ∑ i : Fin n, a i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  simp only [evalHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  have hprod :
      Multiplicative.ofAdd (∑ i : Fin n, a i • Pi.single i (1 : ℤ)) =
        ∏ i : Fin n, Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ a i := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons i s hi ih => rw [Finset.sum_cons, ofAdd_add, ih, Finset.prod_cons, ← ofAdd_zsmul]
  rw [hprod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ map_zpow _ _ _

private theorem sum_errorBallFinset_single_eq_ballGroupRingElem {G : Type*} [CommGroup G] {n : ℕ}
    (t : Fin n → G) (k₁ k₂ : ℕ) :
    (∑ a ∈ errorBallFinset n 2 k₁ k₂,
      MonoidAlgebra.single (evalHom t (Multiplicative.ofAdd a)) (1 : ℤ)) =
      ballGroupRingElem t k₁ k₂ := by
  rw [errorBallFinset_two_eq_union,
    Finset.sum_union (disjoint_zero_union_weightTwo n k₁ k₂),
    Finset.sum_union (disjoint_zero_weightOne n k₁ k₂),
    Finset.sum_singleton, ofAdd_zero, map_one, ← MonoidAlgebra.one_def, ballGroupRingElem_def]
  congr 1
  · congr 1
    rw [weightOneFinset_def, Finset.sum_image (single_pair_injOn n k₁ k₂), Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [evalHom_single]
  · rw [weightTwoFinset_def, Finset.sum_image (double_pair_injOn n k₁ k₂), Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ofAdd_add, map_mul, evalHom_single, evalHom_single, MonoidAlgebra.single_mul_single,
      mul_one]

private theorem sum_single_eq_groupRingUniv_iff_bijective {α G : Type*} [Fintype G]
    (S : Finset α) (f : α → G) (hcard : Fintype.card G = S.card) :
    (∑ a ∈ S, MonoidAlgebra.single (f a) (1 : ℤ)) = groupRingUniv G ↔
      Function.Bijective ((S : Set α).domRestrict f) := by
  classical
  have hcardS : Fintype.card (S : Set α) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
  have hcoeff_sum : ∀ (g : G) (T : Finset α),
      (∑ a ∈ T, MonoidAlgebra.single (f a) (1 : ℤ)).coeff g =
        ∑ a ∈ T, (MonoidAlgebra.single (f a) (1 : ℤ)).coeff g := by
    intro g T
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun hsum ↦ ⟨fun g ↦ ?_, hcardS⟩, fun ⟨hsurj, _⟩ ↦ ?_⟩
  · have hcoeff := congr_arg (fun A : MonoidAlgebra ℤ G ↦ A.coeff g) hsum
    rw [groupRingUniv_apply, hcoeff_sum] at hcoeff
    have hne : ∑ a ∈ S, (MonoidAlgebra.single (f a) (1 : ℤ)).coeff g ≠ 0 := by omega
    obtain ⟨a, ha, ha0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at ha0
    split_ifs at ha0 with hfg
    · exact ⟨⟨a, ha⟩, hfg⟩
    · exact absurd rfl ha0
  · have hbij : Function.Bijective ((S : Set α).domRestrict f) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcardS⟩
    ext g
    rw [groupRingUniv_apply, hcoeff_sum]
    obtain ⟨⟨a, ha⟩, rfl⟩ := hbij.2 g
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      have hfb : f b ≠ f a := fun heq ↦
        hba (congr_arg Subtype.val (hbij.1 (a₁ := ⟨b, hb⟩) (a₂ := ⟨a, ha⟩) heq))
      simp [hfb]
    · intro ha'; exact absurd ha ha'

private theorem image_evalHom_errorBall_eq_union {G : Type*} [CommGroup G] {n : ℕ}
    (t : Fin n ↪ G) (k₁ k₂ : ℕ) :
    (fun a ↦ evalHom t (Multiplicative.ofAdd a)) '' errorBall n 2 k₁ k₂ =
      let T := Set.range t
      let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
      ({1} : Set G) ∪ (⋃ i ∈ I, powerSet T i) ∪
        (⋃ i ∈ I, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j) := by
  classical
  let T := Set.range t
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  rw [← coe_errorBallFinset, errorBallFinset_two_eq_union]
  push_cast
  rw [Set.image_union, Set.image_union, Set.image_singleton, ofAdd_zero, map_one]
  suffices h1 :
      (fun a ↦ evalHom t (Multiplicative.ofAdd a)) '' (weightOneFinset n k₁ k₂ : Set (Fin n → ℤ)) =
        ⋃ i ∈ I, powerSet T i by
    suffices h2 :
        (fun a ↦ evalHom t (Multiplicative.ofAdd a)) ''
          (weightTwoFinset n k₁ k₂ : Set (Fin n → ℤ)) =
          ⋃ i ∈ I, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j by rw [h1, h2]
    ext x
    simp only [weightTwoFinset_def, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
      mem_pairPowerSet]
    constructor
    · rintro ⟨_, ⟨⟨⟨p₁, p₂⟩, k, l⟩, ⟨hlt, hk, hl⟩, rfl⟩, rfl⟩
      rw [ofAdd_add, map_mul, evalHom_single, evalHom_single]
      have hne : t p₁ ≠ t p₂ := fun heq ↦ hlt.ne (t.injective heq)
      rcases le_total k l with hkl | hlk
      · exact ⟨k, hk, l, ⟨hl, hkl⟩, t p₁, ⟨p₁, rfl⟩, t p₂, ⟨p₂, rfl⟩, hne, rfl⟩
      · exact ⟨l, hl, k, ⟨hk, hlk⟩, t p₂, ⟨p₂, rfl⟩, t p₁, ⟨p₁, rfl⟩, hne.symm, by rw [mul_comm]⟩
    · rintro ⟨k, hk, l, ⟨hl, _⟩, _, ⟨p₁, rfl⟩, _, ⟨p₂, rfl⟩, hne, rfl⟩
      rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
      · exact ⟨Pi.single p₁ k + Pi.single p₂ l, ⟨((p₁, p₂), k, l), ⟨hlt, hk, hl⟩, rfl⟩,
          by rw [ofAdd_add, map_mul, evalHom_single, evalHom_single]⟩
      · exact absurd rfl hne
      · exact ⟨Pi.single p₂ l + Pi.single p₁ k, ⟨((p₂, p₁), l, k), ⟨hgt, hl, hk⟩, rfl⟩,
          by rw [ofAdd_add, map_mul, evalHom_single, evalHom_single, mul_comm]⟩
  ext x
  simp only [weightOneFinset_def, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_product, Finset.mem_univ, true_and, Set.mem_iUnion, mem_powerSet]
  exact ⟨fun ⟨_, ⟨⟨p, j⟩, hj, rfl⟩, hx⟩ ↦ ⟨j, hj, t p, ⟨p, rfl⟩, by rw [← hx, evalHom_single]⟩,
    fun ⟨j, hj, _, ⟨p, rfl⟩, hx⟩ ↦ ⟨Pi.single p j, ⟨(p, j), hj, rfl⟩, by rw [evalHom_single, hx]⟩⟩

private theorem bijective_evalHom_iff_isBallTilingSet {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} (t : Fin n ↪ G) (k₁ k₂ : ℕ) :
    (Fintype.card G = 1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2 ∧
      Function.Bijective
        ((errorBall n 2 k₁ k₂).domRestrict (fun a ↦ evalHom t (Multiplicative.ofAdd a)))) ↔
      IsBallTilingSet k₁ k₂ (Set.range t) := by
  let T := Set.range t
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let f : (Fin n → ℤ) → G := fun a ↦ evalHom t (Multiplicative.ofAdd a)
  have hTcard : T.ncard = n := by
    rw [Set.ncard_range_of_injective t.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  constructor
  · rintro ⟨hcard, hbij⟩
    have hinj : Set.InjOn f (errorBall n 2 k₁ k₂) := Set.injOn_iff_injective.mpr hbij.1
    refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, hTcard, hcard]
    · rintro i hi ⟨_, ⟨p, rfl⟩, heq⟩
      have hf0 : f (Pi.single p i) = f 0 := by
        simp only [f, evalHom_single, ofAdd_zero, map_one, heq]
      have hp0 := congr_fun
        (hinj (single_mem_errorBall_two p hi) (zero_mem_errorBall n 2 k₁ k₂) hf0) p
      simp [(mem_puncturedIcc.mp hi).2.2] at hp0
    · rintro i hi j hj _ ⟨_, ⟨p₁, rfl⟩, _, ⟨p₂, rfl⟩, hne, heq⟩
      have hpne : p₁ ≠ p₂ := fun h ↦ hne (congr_arg t h)
      have hf0 : f (Pi.single p₁ i + Pi.single p₂ j) = f 0 := by
        simp only [f, ofAdd_add, map_mul, evalHom_single, ofAdd_zero, map_one, heq]
      have hp0 := congr_fun
        (hinj (single_add_single_mem_errorBall_two hpne hi hj) (zero_mem_errorBall n 2 k₁ k₂) hf0)
        p₁
      simp [Pi.single_eq_of_ne hpne, (mem_puncturedIcc.mp hi).2.2] at hp0
    · intro i hi j hj hij
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, rfl⟩, heq⟩
      have hp12 := hinj (single_mem_errorBall_two p₁ hi) (single_mem_errorBall_two p₂ hj)
        (by simp only [f, evalHom_single, heq])
      by_cases hp : p₁ = p₂
      · subst hp
        have hv := congr_fun hp12 p₁
        rw [Pi.single_eq_same, Pi.single_eq_same] at hv
        exact hij hv
      · have hv := congr_fun hp12 p₁
        simp [Pi.single_eq_of_ne hp, (mem_puncturedIcc.mp hi).2.2] at hv
    · intro l hl i hi j hj _
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨_, ⟨p₁, rfl⟩, _, ⟨p₂, rfl⟩, hne, heq⟩
      have hpne : p₁ ≠ p₂ := fun h ↦ hne (congr_arg t h)
      have hp12 := hinj (single_mem_errorBall_two p hl)
        (single_add_single_mem_errorBall_two hpne hi hj)
        (by simp only [f, ofAdd_add, map_mul, evalHom_single, heq])
      have hw := congr_arg hammingNorm hp12
      rw [hammingNorm_single p (mem_puncturedIcc.mp hl).2.2,
        hammingNorm_single_add_single hpne (mem_puncturedIcc.mp hi).2.2
          (mem_puncturedIcc.mp hj).2.2] at hw
      omega
    · intro i₁ hi₁ j₁ hj₁ hle₁ i₂ hi₂ j₂ hj₂ hle₂ hpair
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p₁, rfl⟩, _, ⟨q₁, rfl⟩, hne₁, rfl⟩ ⟨_, ⟨p₂, rfl⟩, _, ⟨q₂, rfl⟩, hne₂, heq⟩
      have hpq₁ : p₁ ≠ q₁ := fun h ↦ hne₁ (congr_arg t h)
      have hpq₂ : p₂ ≠ q₂ := fun h ↦ hne₂ (congr_arg t h)
      have hp12 := hinj (single_add_single_mem_errorBall_two hpq₁ hi₁ hj₁)
        (single_add_single_mem_errorBall_two hpq₂ hi₂ hj₂)
        (by simp only [f, ofAdd_add, map_mul, evalHom_single, heq])
      have hi₁0 : i₁ ≠ 0 := (mem_puncturedIcc.mp hi₁).2.2
      have hj₁0 : j₁ ≠ 0 := (mem_puncturedIcc.mp hj₁).2.2
      have hvp₁ := congr_fun hp12 p₁
      have hvq₁ := congr_fun hp12 q₁
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq₁,
        Pi.single_eq_of_ne hpq₁.symm, add_zero, zero_add] at hvp₁ hvq₁
      by_cases hp₁₂ : p₁ = p₂
      · subst hp₁₂
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq₂, add_zero] at hvp₁
        have hq₁₂ : q₁ = q₂ := by
          by_contra hqne
          rw [Pi.single_eq_of_ne hpq₁.symm, Pi.single_eq_of_ne hqne, add_zero] at hvq₁
          exact hj₁0 hvq₁
        subst hq₁₂
        rw [Pi.single_eq_of_ne hpq₁.symm, Pi.single_eq_same, zero_add] at hvq₁
        exact hpair (Prod.ext hvp₁ hvq₁)
      · have hp₁q₂ : p₁ = q₂ := by
          by_contra hpne
          rw [Pi.single_eq_of_ne hp₁₂, Pi.single_eq_of_ne hpne, add_zero] at hvp₁
          exact hi₁0 hvp₁
        subst hp₁q₂
        rw [Pi.single_eq_of_ne hp₁₂, Pi.single_eq_same, zero_add] at hvp₁
        have hq₁p₂ : q₁ = p₂ := by
          by_contra hqne
          rw [Pi.single_eq_of_ne hqne, Pi.single_eq_of_ne hpq₁.symm, add_zero] at hvq₁
          exact hj₁0 hvq₁
        subst hq₁p₂
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq₁.symm, add_zero] at hvq₁
        exact hpair (Prod.ext (by omega) (by omega))
    · rw [← image_evalHom_errorBall_eq_union, ← Set.range_domRestrict]
      exact Set.range_eq_univ.mpr hbij.2
  · rintro ⟨_, hcardG, _, _, _, _, _, huniv⟩
    have hcard : Fintype.card G = 1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, hcardG, hTcard]
    refine ⟨hcard, ?_⟩
    have hsurj : Function.Surjective ((errorBall n 2 k₁ k₂).domRestrict f) := by
      rw [← Set.range_eq_univ, Set.range_domRestrict, image_evalHom_errorBall_eq_union]
      exact huniv
    let finBall : Fintype (errorBall n 2 k₁ k₂) := (finite_errorBall n 2 k₁ k₂).fintype
    have hcardBall : Fintype.card (errorBall n 2 k₁ k₂) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_errorBall_two, hcard]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcardBall⟩

private theorem exists_embedding_of_finite {G : Type*} {T : Set G} (hT : T.Finite) {n : ℕ}
    (hn : T.ncard = n) :
    ∃ t : Fin n ↪ G, Set.range t = T := by
  let e : Fin n ≃ T := (hT.equivFinOfCardEq hn).symm
  refine ⟨⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij)⟩, ?_⟩
  ext x
  simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
    fun hx ↦ ⟨e.symm ⟨x, hx⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-! #### Main characterizations for `𝓑(n, 2, k₁, k₂)` -/

/-- For `0 < k₁ + k₂`, a lattice tiling of `ℤⁿ` by `𝓑(n, 2, k₁, k₂)` exists if and only if there
exist a finite commutative group `G` of order `1 + n (k₁ + k₂) + n.choose 2 * (k₁ + k₂)^2` and an
embedding `t : Fin n ↪ G` satisfying `groupRingUniv G = ballGroupRingElem t k₁ k₂`. -/
theorem hasLatticeTiling_errorBall_two_iff_groupRing {n k₁ k₂ : ℕ} (hk : 0 < k₁ + k₂) :
    HasLatticeTiling (errorBall n 2 k₁ k₂) ↔
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (t : Fin n ↪ G),
        Fintype.card G = 1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2 ∧
          groupRingUniv G = ballGroupRingElem t k₁ k₂ := by
  rw [hasLatticeTiling_iff_exists_commGroup (finite_errorBall n 2 k₁ k₂), ncard_errorBall_two]
  constructor
  · rintro ⟨G, instCG, instFG, φ, hcard, hbij⟩
    let t₀ : Fin n → G := fun i ↦ φ (Multiplicative.ofAdd (Pi.single i 1))
    have hbij_eval :
        Function.Bijective
          ((errorBall n 2 k₁ k₂).domRestrict (fun a ↦ evalHom t₀ (Multiplicative.ofAdd a))) := by
      have heq :
          (errorBall n 2 k₁ k₂).domRestrict (fun a ↦ evalHom t₀ (Multiplicative.ofAdd a)) =
            (errorBall n 2 k₁ k₂).domRestrict (fun a ↦ φ (Multiplicative.ofAdd a)) := by
        ext ⟨a, _⟩; exact (hom_eq_evalHom φ a).symm
      rwa [heq]
    have ht_inj : Function.Injective t₀ := by
      intro i₁ i₂ heq
      by_contra hne
      have hinj : Set.InjOn (fun a ↦ evalHom t₀ (Multiplicative.ofAdd a))
          (errorBall n 2 k₁ k₂) := Set.injOn_iff_injective.mpr hbij_eval.1
      have hexp : ∃ s ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), s = 1 ∨ s = -1 := by
        by_cases hk₁ : 1 ≤ k₁
        · exact ⟨1, by rw [mem_puncturedIcc]; omega, Or.inl rfl⟩
        · exact ⟨-1, by rw [mem_puncturedIcc]; omega, Or.inr rfl⟩
      obtain ⟨s, hs, _⟩ := hexp
      have hs0 : s ≠ 0 := (mem_puncturedIcc.mp hs).2.2
      have hval := congr_fun (hinj (single_mem_errorBall_two i₁ hs) (single_mem_errorBall_two i₂ hs)
        (by simp [evalHom_single, heq])) i₁
      simp [Pi.single_eq_of_ne hne, hs0] at hval
    let t : Fin n ↪ G := ⟨t₀, ht_inj⟩
    refine ⟨G, instCG, instFG, t, hcard, ?_⟩
    rw [← sum_errorBallFinset_single_eq_ballGroupRingElem]
    symm
    rw [sum_single_eq_groupRingUniv_iff_bijective (errorBallFinset n 2 k₁ k₂)
      (fun a ↦ evalHom t (Multiplicative.ofAdd a)) (by rw [card_errorBallFinset_two, hcard]),
      coe_errorBallFinset]
    exact hbij_eval
  · rintro ⟨G, instCG, instFG, t, hcard, hgr⟩
    refine ⟨G, instCG, instFG, evalHom t, hcard, ?_⟩
    rw [← coe_errorBallFinset, ← sum_single_eq_groupRingUniv_iff_bijective
      (errorBallFinset n 2 k₁ k₂) (fun a ↦ evalHom t (Multiplicative.ofAdd a))
      (by rw [card_errorBallFinset_two, hcard]),
      sum_errorBallFinset_single_eq_ballGroupRingElem]
    exact hgr.symm

/-- For `0 < k₁ + k₂`, a lattice tiling of `ℤⁿ` by `𝓑(n, 2, k₁, k₂)` exists if and only if there
exist a finite commutative group `G` and a subset `T ⊆ G` of cardinality `n` satisfying
`IsBallTilingSet k₁ k₂ T`. -/
theorem hasLatticeTiling_errorBall_two_iff_isBallTilingSet {n k₁ k₂ : ℕ} (hk : 0 < k₁ + k₂) :
    HasLatticeTiling (errorBall n 2 k₁ k₂) ↔
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (T : Set G),
        T.ncard = n ∧ IsBallTilingSet k₁ k₂ T := by
  rw [hasLatticeTiling_errorBall_two_iff_groupRing hk]
  constructor
  · rintro ⟨G, instCG, instFG, t, hcard, hgr⟩
    refine ⟨G, instCG, instFG, Set.range t, ?_, ?_⟩
    · rw [Set.ncard_range_of_injective t.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [← bijective_evalHom_iff_isBallTilingSet]
      refine ⟨hcard, ?_⟩
      rw [← coe_errorBallFinset, ← sum_single_eq_groupRingUniv_iff_bijective
        (errorBallFinset n 2 k₁ k₂) (fun a ↦ evalHom t (Multiplicative.ofAdd a))
        (by rw [card_errorBallFinset_two, hcard]),
        sum_errorBallFinset_single_eq_ballGroupRingElem]
      exact hgr.symm
  · rintro ⟨G, instCG, instFG, T, hTcard, hT⟩
    obtain ⟨t, hrange⟩ := exists_embedding_of_finite (Set.toFinite T) hTcard
    rw [← hrange] at hT
    obtain ⟨hcard, hbij⟩ := (bijective_evalHom_iff_isBallTilingSet t k₁ k₂).mpr hT
    refine ⟨G, instCG, instFG, t, hcard, ?_⟩
    rw [← sum_errorBallFinset_single_eq_ballGroupRingElem]
    symm
    rw [sum_single_eq_groupRingUniv_iff_bijective (errorBallFinset n 2 k₁ k₂)
      (fun a ↦ evalHom t (Multiplicative.ofAdd a)) (by rw [card_errorBallFinset_two, hcard]),
      coe_errorBallFinset]
    exact hbij

/-! ### 7. Downstream API for `IsBallTilingSet` -/

namespace IsBallTilingSet

section CommGroup

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-- The ambient group `G` of an `IsBallTilingSet` is finite. -/
theorem finite_group (h : IsBallTilingSet k₁ k₂ T) : Finite G := h.1

/-- Every `IsBallTilingSet` is a finite subset of `G`. -/
theorem finite_set (h : IsBallTilingSet k₁ k₂ T) : T.Finite := by
  have := h.finite_group; exact Set.toFinite T

/-- The group order formula `Nat.card G = 1 + |T|(k₁ + k₂) + (|T|.choose 2)(k₁ + k₂)^2`. -/
theorem card_group (h : IsBallTilingSet k₁ k₂ T) :
    Nat.card G = 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2 :=
  h.2.1

/-- `1 ∉ T^{(i)}` for every `i ∈ [-k₂, k₁]^*`. -/
theorem one_notMem_powerSet (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (1 : G) ∉ powerSet T i :=
  h.2.2.1 i hi

/-- `1 ∉ S(i, j)` for all `i, j ∈ [-k₂, k₁]^*`. -/
theorem one_notMem_pairPowerSet (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (1 : G) ∉ pairPowerSet T i j := by
  rcases le_total i j with hij | hji
  · exact h.2.2.2.1 i hi j hj hij
  · rw [pairPowerSet_comm]; exact h.2.2.2.1 j hj i hi hji

/-- `T^{(i)}` and `T^{(j)}` are disjoint for distinct `i, j ∈ [-k₂, k₁]^*`. -/
theorem disjoint_powerSet (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hij : i ≠ j) :
    Disjoint (powerSet T i) (powerSet T j) :=
  h.2.2.2.2.1 i hi j hj hij

/-- `T^{(l)}` and `S(i, j)` are disjoint for all `l, i, j ∈ [-k₂, k₁]^*`. -/
theorem disjoint_powerSet_pairPowerSet (h : IsBallTilingSet k₁ k₂ T) {l i j : ℤ}
    (hl : l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    Disjoint (powerSet T l) (pairPowerSet T i j) := by
  rcases le_total i j with hij | hji
  · exact h.2.2.2.2.2.1 l hl i hi j hj hij
  · rw [pairPowerSet_comm]; exact h.2.2.2.2.2.1 l hl j hj i hi hji

/-- `S(i₁, j₁)` and `S(i₂, j₂)` are disjoint for distinct ordered pairs `(i₁, j₁) ≠ (i₂, j₂)` with
`i₁ ≤ j₁` and `i₂ ≤ j₂` in `[-k₂, k₁]^*`. -/
theorem disjoint_pairPowerSet (h : IsBallTilingSet k₁ k₂ T) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hle₁ : i₁ ≤ j₁)
    (hi₂ : i₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hle₂ : i₂ ≤ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (pairPowerSet T i₁ j₁) (pairPowerSet T i₂ j₂) :=
  h.2.2.2.2.2.2.1 i₁ hi₁ j₁ hj₁ hle₁ i₂ hi₂ j₂ hj₂ hle₂ hne

/-- Every element of `G` belongs to `{1}`, to some `T^{(i)}` with `i ∈ [-k₂, k₁]^*`, or to some
`S(i, j)` with `i, j ∈ [-k₂, k₁]^*` and `i ≤ j`. -/
theorem mem_partition (h : IsBallTilingSet k₁ k₂ T) (x : G) :
    x = 1 ∨ (∃ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), x ∈ powerSet T i) ∨
      ∃ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
        ∃ j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), i ≤ j ∧ x ∈ pairPowerSet T i j := by
  have hx : x ∈ ({1} : Set G) ∪ (⋃ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), powerSet T i) ∪
      (⋃ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
        ⋃ j ∈ (puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter (i ≤ ·), pairPowerSet T i j) := by
    rw [h.2.2.2.2.2.2.2]; exact Set.mem_univ x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter] at hx
  rcases hx with (rfl | ⟨i, hi, hxi⟩) | ⟨i, hi, j, ⟨hj, hij⟩, hxij⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, hi, hxi⟩)
  · exact Or.inr (Or.inr ⟨i, hi, j, hj, hij, hxij⟩)

private theorem exists_embedding_and_bijective (h : IsBallTilingSet k₁ k₂ T) :
    ∃ t : Fin T.ncard ↪ G,
      Set.range t = T ∧
        Function.Bijective
          ((errorBall T.ncard 2 k₁ k₂).domRestrict
            (fun a ↦ evalHom t (Multiplicative.ofAdd a))) := by
  have hG : Finite G := h.finite_group
  let fG : Fintype G := Fintype.ofFinite G
  obtain ⟨t, hrange⟩ := exists_embedding_of_finite h.finite_set rfl
  have hT' : IsBallTilingSet k₁ k₂ (Set.range t) := hrange.symm ▸ h
  exact ⟨t, hrange, ((bijective_evalHom_iff_isBallTilingSet t k₁ k₂).mpr hT').2⟩

/-- Any `IsBallTilingSet k₁ k₂ T` induces a lattice tiling of `ℤ^{|T|}` by
`𝓑(|T|, 2, k₁, k₂)`. -/
theorem hasLatticeTiling_errorBall (h : IsBallTilingSet k₁ k₂ T) :
    HasLatticeTiling (errorBall T.ncard 2 k₁ k₂) := by
  obtain ⟨t, -, hbij⟩ := h.exists_embedding_and_bijective
  exact hasLatticeTiling_of_bijective (evalHom t) hbij

/-- For every `i ∈ [-k₂, k₁]^*`, the power map `g ↦ g^i` is injective on `T`. -/
theorem injOn_zpow (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    Set.InjOn (fun g : G ↦ g ^ i) T := by
  obtain ⟨t, hrange, hbij⟩ := h.exists_embedding_and_bijective
  have hinj := Set.injOn_iff_injective.mpr hbij.1
  intro g₁ hg₁ g₂ hg₂ heq
  rw [← hrange] at hg₁ hg₂
  obtain ⟨p₁, rfl⟩ := hg₁; obtain ⟨p₂, rfl⟩ := hg₂
  have hp12 := hinj (single_mem_errorBall_two p₁ hi) (single_mem_errorBall_two p₂ hi)
    (by simp [evalHom_single, heq])
  by_cases hp : p₁ = p₂
  · rw [hp]
  · have hv := congr_fun hp12 p₁
    simp [Pi.single_eq_of_ne hp, (mem_puncturedIcc.mp hi).2.2] at hv

/-- For every `i ∈ [-k₂, k₁]^*`, `(powerSet T i).ncard = T.ncard`. -/
theorem ncard_powerSet (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (powerSet T i).ncard = T.ncard :=
  (h.injOn_zpow hi).ncard_image

/-- For `i ∈ [-k₂, k₁]^*` and distinct pairs `g₁ ≠ h₁`, `g₂ ≠ h₂` in `T`, equality
`g₁^i * h₁^i = g₂^i * h₂^i` implies `{g₁, h₁} = {g₂, h₂}`. -/
theorem pairPowerSet_inj_unordered (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    {g₁ h₁ g₂ h₂ : G} (hg₁ : g₁ ∈ T) (hh₁ : h₁ ∈ T) (hg₂ : g₂ ∈ T) (hh₂ : h₂ ∈ T)
    (hne₁ : g₁ ≠ h₁) (hne₂ : g₂ ≠ h₂) (heq : g₁ ^ i * h₁ ^ i = g₂ ^ i * h₂ ^ i) :
    ({g₁, h₁} : Set G) = {g₂, h₂} := by
  obtain ⟨t, hrange, hbij⟩ := h.exists_embedding_and_bijective
  have hinj := Set.injOn_iff_injective.mpr hbij.1
  rw [← hrange] at hg₁ hh₁ hg₂ hh₂
  obtain ⟨p₁, rfl⟩ := hg₁; obtain ⟨q₁, rfl⟩ := hh₁
  obtain ⟨p₂, rfl⟩ := hg₂; obtain ⟨q₂, rfl⟩ := hh₂
  have hpq₁ : p₁ ≠ q₁ := fun hp ↦ hne₁ (congr_arg t hp)
  have hpq₂ : p₂ ≠ q₂ := fun hp ↦ hne₂ (congr_arg t hp)
  have hi0 : i ≠ 0 := (mem_puncturedIcc.mp hi).2.2
  have hp12 := hinj (single_add_single_mem_errorBall_two hpq₁ hi hi)
    (single_add_single_mem_errorBall_two hpq₂ hi hi)
    (by simp [ofAdd_add, map_mul, evalHom_single, heq])
  have hvp₁ := congr_fun hp12 p₁
  have hvq₁ := congr_fun hp12 q₁
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq₁,
    Pi.single_eq_of_ne hpq₁.symm, add_zero, zero_add] at hvp₁ hvq₁
  have hp₁_mem : p₁ = p₂ ∨ p₁ = q₂ := by
    by_contra hnot; push Not at hnot
    simp [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, hi0] at hvp₁
  have hq₁_mem : q₁ = p₂ ∨ q₁ = q₂ := by
    by_contra hnot; push Not at hnot
    simp [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, hi0] at hvq₁
  rcases hp₁_mem with rfl | rfl <;> rcases hq₁_mem with rfl | rfl
  · exact absurd rfl hpq₁
  · rfl
  · rw [Set.pair_comm]
  · exact absurd rfl hpq₁

/-- For distinct `i, j ∈ [-k₂, k₁]^*` and distinct pairs `g₁ ≠ h₁`, `g₂ ≠ h₂` in `T`, equality
`g₁^i * h₁^j = g₂^i * h₂^j` implies `g₁ = g₂` and `h₁ = h₂`. -/
theorem pairPowerSet_inj_of_ne (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hij : i ≠ j)
    {g₁ h₁ g₂ h₂ : G} (hg₁ : g₁ ∈ T) (hh₁ : h₁ ∈ T) (hg₂ : g₂ ∈ T) (hh₂ : h₂ ∈ T)
    (hne₁ : g₁ ≠ h₁) (hne₂ : g₂ ≠ h₂) (heq : g₁ ^ i * h₁ ^ j = g₂ ^ i * h₂ ^ j) :
    g₁ = g₂ ∧ h₁ = h₂ := by
  obtain ⟨t, hrange, hbij⟩ := h.exists_embedding_and_bijective
  have hinj := Set.injOn_iff_injective.mpr hbij.1
  rw [← hrange] at hg₁ hh₁ hg₂ hh₂
  obtain ⟨p₁, rfl⟩ := hg₁; obtain ⟨q₁, rfl⟩ := hh₁
  obtain ⟨p₂, rfl⟩ := hg₂; obtain ⟨q₂, rfl⟩ := hh₂
  have hpq₁ : p₁ ≠ q₁ := fun hp ↦ hne₁ (congr_arg t hp)
  have hpq₂ : p₂ ≠ q₂ := fun hp ↦ hne₂ (congr_arg t hp)
  have hi0 : i ≠ 0 := (mem_puncturedIcc.mp hi).2.2
  have hj0 : j ≠ 0 := (mem_puncturedIcc.mp hj).2.2
  have hp12 := hinj (single_add_single_mem_errorBall_two hpq₁ hi hj)
    (single_add_single_mem_errorBall_two hpq₂ hi hj)
    (by simp [ofAdd_add, map_mul, evalHom_single, heq])
  have hvp₁ := congr_fun hp12 p₁
  have hvq₁ := congr_fun hp12 q₁
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq₁,
    Pi.single_eq_of_ne hpq₁.symm, add_zero, zero_add] at hvp₁ hvq₁
  have hp₁_eq : p₁ = p₂ := by
    by_contra hpne
    by_cases hp₁q₂ : p₁ = q₂
    · subst hp₁q₂
      rw [Pi.single_eq_of_ne hpne, Pi.single_eq_same, zero_add] at hvp₁
      exact hij hvp₁
    · simp [Pi.single_eq_of_ne hpne, Pi.single_eq_of_ne hp₁q₂, hi0] at hvp₁
  have hq₁_eq : q₁ = q₂ := by
    by_contra hqne
    by_cases hq₁p₂ : q₁ = p₂
    · subst hq₁p₂
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hqne, add_zero] at hvq₁
      exact hij hvq₁.symm
    · simp [Pi.single_eq_of_ne hq₁p₂, Pi.single_eq_of_ne hqne, hj0] at hvq₁
  exact ⟨congr_arg t hp₁_eq, congr_arg t hq₁_eq⟩

/-- For `i ∈ [-k₂, k₁]^*`, `(pairPowerSet T i i).ncard = T.ncard.choose 2`. -/
theorem ncard_pairPowerSet_diag (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (pairPowerSet T i i).ncard = T.ncard.choose 2 := by
  classical
  obtain ⟨t, hrange, _⟩ := h.exists_embedding_and_bijective
  have htmem : ∀ p : Fin T.ncard, t p ∈ T := fun p ↦ hrange.subset ⟨p, rfl⟩
  let S := Finset.univ.filter fun p : Fin T.ncard × Fin T.ncard ↦ p.1 < p.2
  have heq : pairPowerSet T i i = (fun p : Fin T.ncard × Fin T.ncard ↦ t p.1 ^ i * t p.2 ^ i) ''
      (S : Set (Fin T.ncard × Fin T.ncard)) := by
    ext x
    simp only [S, mem_pairPowerSet, ← hrange, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hne, rfl⟩
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact ⟨(p, q), hlt, rfl⟩
      · exact absurd rfl hne
      · exact ⟨(q, p), hgt, by rw [mul_comm]⟩
    · rintro ⟨⟨p, q⟩, hlt, rfl⟩
      exact ⟨t p, ⟨p, rfl⟩, t q, ⟨q, rfl⟩, fun he ↦ hlt.ne (t.injective he), rfl⟩
  have hinjS :
      Set.InjOn (fun p : Fin T.ncard × Fin T.ncard ↦ t p.1 ^ i * t p.2 ^ i)
        (S : Set (Fin T.ncard × Fin T.ncard)) := by
    intro ⟨p₁, q₁⟩ hp₁ ⟨p₂, q₂⟩ hp₂ hmul
    have hlt₁ : p₁ < q₁ := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : p₂ < q₂ := (Finset.mem_filter.mp hp₂).2
    have hset := h.pairPowerSet_inj_unordered hi (htmem p₁) (htmem q₁) (htmem p₂) (htmem q₂)
      (fun he ↦ hlt₁.ne (t.injective he)) (fun he ↦ hlt₂.ne (t.injective he)) hmul
    have hm₁ : t p₁ ∈ ({t p₂, t q₂} : Set G) := by rw [← hset]; simp
    have hm₂ : t q₁ ∈ ({t p₂, t q₂} : Set G) := by rw [← hset]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, t.injective.eq_iff] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · exact absurd rfl hlt₁.ne
    · rfl
    · exact absurd (hlt₁.trans hlt₂) (lt_irrefl _)
    · exact absurd rfl hlt₁.ne
  rw [heq, hinjS.ncard_image, Set.ncard_coe_finset, card_lt_pairs_fin]

/-- For distinct `i, j ∈ [-k₂, k₁]^*`, `(pairPowerSet T i j).ncard = T.ncard * (T.ncard - 1)`. -/
theorem ncard_pairPowerSet_of_ne (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hij : i ≠ j) :
    (pairPowerSet T i j).ncard = T.ncard * (T.ncard - 1) := by
  classical
  obtain ⟨t, hrange, _⟩ := h.exists_embedding_and_bijective
  have htmem : ∀ p : Fin T.ncard, t p ∈ T := fun p ↦ hrange.subset ⟨p, rfl⟩
  let D := Finset.univ.biUnion fun a : Fin T.ncard ↦
    ((Finset.univ : Finset (Fin T.ncard)).erase a).image fun b ↦ (a, b)
  have hmemD : ∀ p : Fin T.ncard × Fin T.ncard, p ∈ D ↔ p.1 ≠ p.2 := by
    intro ⟨a, b⟩; simp [D, eq_comm]
  have heq : pairPowerSet T i j = (fun p : Fin T.ncard × Fin T.ncard ↦ t p.1 ^ i * t p.2 ^ j) ''
      (D : Set (Fin T.ncard × Fin T.ncard)) := by
    ext x
    simp only [mem_pairPowerSet, ← hrange, Set.mem_range, Set.mem_image, Finset.mem_coe, hmemD]
    exact ⟨fun ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hne, hmul⟩ ↦
        ⟨(p, q), fun hp ↦ hne (congr_arg t hp), hmul⟩,
      fun ⟨⟨p, q⟩, hpq, hmul⟩ ↦ ⟨t p, ⟨p, rfl⟩, t q, ⟨q, rfl⟩, fun he ↦ hpq (t.injective he), hmul⟩⟩
  have hinjD :
      Set.InjOn (fun p : Fin T.ncard × Fin T.ncard ↦ t p.1 ^ i * t p.2 ^ j)
        (D : Set (Fin T.ncard × Fin T.ncard)) := by
    intro ⟨p₁, q₁⟩ hp₁ ⟨p₂, q₂⟩ hp₂ hmul
    have hpq₁ : p₁ ≠ q₁ := (hmemD _).mp hp₁
    have hpq₂ : p₂ ≠ q₂ := (hmemD _).mp hp₂
    obtain ⟨he₁, he₂⟩ := h.pairPowerSet_inj_of_ne hi hj hij
      (htmem p₁) (htmem q₁) (htmem p₂) (htmem q₂)
      (fun he ↦ hpq₁ (t.injective he)) (fun he ↦ hpq₂ (t.injective he)) hmul
    exact Prod.ext (t.injective he₁) (t.injective he₂)
  have hcardD : D.card = T.ncard * (T.ncard - 1) := by
    have hdisj : ((Finset.univ : Finset (Fin T.ncard)) : Set (Fin T.ncard)).PairwiseDisjoint
        (fun a : Fin T.ncard ↦
          ((Finset.univ : Finset (Fin T.ncard)).erase a).image fun b ↦ (a, b)) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro _ ha₁ ha₂
      obtain ⟨b₁, -, hp₁⟩ := Finset.mem_image.mp ha₁
      obtain ⟨b₂, -, hp₂⟩ := Finset.mem_image.mp ha₂
      exact hne (congr_arg Prod.fst (hp₁.trans hp₂.symm))
    have himg : ∀ a : Fin T.ncard,
        (((Finset.univ : Finset (Fin T.ncard)).erase a).image fun b ↦ (a, b)).card =
          T.ncard - 1 := by
      intro a
      have hinj_a : Function.Injective (fun b : Fin T.ncard ↦ (a, b)) :=
        fun b₁ b₂ h ↦ (Prod.ext_iff.mp h).2
      rw [Finset.card_image_of_injective _ hinj_a, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin]
    rw [Finset.card_biUnion hdisj]
    simp [himg]
  rw [heq, hinjD.ncard_image, Set.ncard_coe_finset, hcardD]

/-- When `0 < k₁ + k₂`, the identity element `1` does not belong to `T`. -/
theorem one_notMem (h : IsBallTilingSet k₁ k₂ T) (hk : 0 < k₁ + k₂) : (1 : G) ∉ T := by
  intro h1
  by_cases hk₁ : 1 ≤ k₁
  · exact h.one_notMem_powerSet (by rw [mem_puncturedIcc]; omega) ⟨1, h1, one_zpow 1⟩
  · exact h.one_notMem_powerSet (by rw [mem_puncturedIcc]; omega) ⟨1, h1, one_zpow (-1)⟩

end CommGroup

end IsBallTilingSet

/-! ### 8. Concrete intended-domain witness in `Multiplicative (ZMod 16)` -/

/-- Concrete two-element tiling subset `{1, 4}` in `Multiplicative (ZMod 16)` witnessing a lattice
tiling of `ℤ²` by `𝓑(2, 2, 2, 1)`. -/
def zmod16TilingSet : Set (Multiplicative (ZMod 16)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4}

/-- `zmod16TilingSet` satisfies `IsBallTilingSet 2 1` in `Multiplicative (ZMod 16)`. -/
theorem isBallTilingSet_zmod16 : IsBallTilingSet 2 1 zmod16TilingSet := by
  let fG : Fintype (Multiplicative (ZMod 16)) :=
    Fintype.ofEquiv (ZMod 16) Multiplicative.ofAdd
  let t : Fin 2 ↪ Multiplicative (ZMod 16) :=
    ⟨fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 4, by decide⟩
  have hrange : Set.range t = zmod16TilingSet := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [t, zmod16TilingSet]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, ← @bijective_evalHom_iff_isBallTilingSet _ _ fG]
  have hcard : @Fintype.card (Multiplicative (ZMod 16)) fG =
      1 + 2 * (2 + 1) + (2 : ℕ).choose 2 * (2 + 1) ^ 2 := by
    have hc : @Fintype.card (Multiplicative (ZMod 16)) fG = Fintype.card (ZMod 16) :=
      @Fintype.card_congr _ _ fG _ Multiplicative.ofAdd.symm
    rw [hc, ZMod.card]
    decide
  refine ⟨hcard, ?_⟩
  let f : (Fin 2 → ℤ) → Multiplicative (ZMod 16) :=
    fun a ↦ Multiplicative.ofAdd ((a 0 : ZMod 16) + 4 * (a 1 : ZMod 16))
  have hf_eq : ∀ a : Fin 2 → ℤ, evalHom t (Multiplicative.ofAdd a) = f a := by
    intro a
    simp only [evalHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, f]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    have ht0 : t 0 = Multiplicative.ofAdd 1 := rfl
    have ht1 : t 1 = Multiplicative.ofAdd 4 := rfl
    rw [ht0, ht1, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul, zsmul_eq_mul,
      mul_one, mul_comm (a 1 : ZMod 16) 4]
  have hsurj : Function.Surjective ((errorBall 2 2 2 1).domRestrict f) := by
    intro g
    let n : ℕ := (Multiplicative.toAdd g).val
    have hn : n < 16 := ZMod.val_lt _
    let q : ℤ := (n / 4 : ℕ)
    let r : ℤ := (n % 4 : ℕ)
    let a₁ : ℤ := if r = 3 then -1 else r
    let a₂raw : ℤ := if r = 3 then q + 1 else q
    let a₂ : ℤ := if a₂raw = 3 then -1 else if a₂raw = 4 then 0 else a₂raw
    let a : Fin 2 → ℤ := fun i ↦ if i = 0 then a₁ else a₂
    have ha_mem : a ∈ errorBall 2 2 2 1 := by
      refine ⟨fun i ↦ ?_, hammingNorm_le_fin a⟩
      fin_cases i <;> dsimp [a, a₁, a₂, a₂raw, q, r] <;> omega
    refine ⟨⟨a, ha_mem⟩, Multiplicative.toAdd.injective ?_⟩
    have hgn : ((n : ℕ) : ZMod 16) = Multiplicative.toAdd g := ZMod.natCast_zmod_val _
    change ((a 0 : ZMod 16) + 4 * (a 1 : ZMod 16)) = Multiplicative.toAdd g
    rw [← hgn]
    have ha0 : a 0 = a₁ := rfl
    have ha1 : a 1 = a₂ := rfl
    rw [ha0, ha1]
    have hmod : (a₁ + 4 * a₂ - (n : ℤ)) % 16 = 0 := by dsimp [a₁, a₂, a₂raw, q, r]; omega
    have hcast : ((a₁ + 4 * a₂ - (n : ℤ) : ℤ) : ZMod 16) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr (Int.dvd_of_emod_eq_zero hmod)
    push_cast at hcast
    exact sub_eq_zero.mp hcast
  let finBall : Fintype (errorBall 2 2 2 1) := (finite_errorBall 2 2 2 1).fintype
  have hcardBall : Fintype.card (errorBall 2 2 2 1) =
      @Fintype.card (Multiplicative (ZMod 16)) fG := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_errorBall_two, hcard]
  have hbij_f : Function.Bijective ((errorBall 2 2 2 1).domRestrict f) :=
    (@Fintype.bijective_iff_surjective_and_card _ _ finBall fG _).mpr ⟨hsurj, hcardBall⟩
  have hrestrict :
      (errorBall 2 2 2 1).domRestrict (fun a ↦ evalHom t (Multiplicative.ofAdd a)) =
        (errorBall 2 2 2 1).domRestrict f := by
    ext ⟨a, _⟩; exact hf_eq a
  rwa [hrestrict]

/-- There exists a lattice tiling of `ℤ²` by the two-coordinate error ball `𝓑(2, 2, 2, 1)`. -/
theorem hasLatticeTiling_errorBall_two_two_one : HasLatticeTiling (errorBall 2 2 2 1) := by
  have hcard : zmod16TilingSet.ncard = 2 :=
    Set.ncard_pair (by decide : (Multiplicative.ofAdd (1 : ZMod 16)) ≠ Multiplicative.ofAdd 4)
  have h := isBallTilingSet_zmod16.hasLatticeTiling_errorBall
  rwa [hcard] at h


end Papers.arxiv_2505_08495
