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
public import Mathlib.Tactic.IntervalCases
public import Papers.arxiv_2505_08495.IntersectionBounds

/-!
# Witness Construction and Dimension Bounds for `𝓑(n, 2, 3, 0)`

This module constructs the explicit `n = 3` lattice tiling witness in `Multiplicative (ZMod 37)`
and establishes the pairwise power-set cardinality bounds, pairwise intersection sum estimates,
fourth-power fiber bounds, and upper bound `|T| ≤ 6` from Section 3 of `arXiv:2505.08495v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.zmod37TilingSet`,
  `Papers.arxiv_2505_08495.isBallTilingSet_three_zero_zmod37`,
  `Papers.arxiv_2505_08495.hasLatticeTiling_errorBall_three_three_zero`: explicit lattice tiling
  witness `{1, 10, 26}` in `Multiplicative (ZMod 37)` for `n = 3`.
* `Papers.arxiv_2505_08495.mem_errorBall_two_cases`: support-decomposition lemma for elements of
  `errorBall n 2 k₁ 0` into weight `0`, `1`, or `2`.
* `Papers.arxiv_2505_08495.threeZeroPairs`: the `8`-element index set
  `𝒳 = {(i, j) | i ∈ [-3, -1], j ∈ [1, 3], j - i ≤ 5}`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_three_zero_of_sub_le_three`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_three_zero_of_sub_eq_four_ge`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_three_zero_of_sub_eq_five`:
  cardinality identities and lower bounds for `S(i, j)` with `(i, j) ∈ 𝒳`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.maxFiberCard_four_le_four`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_le_six_of_three_zero`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.seven_mul_ncard_le_three_zero`: fiber bound
  `maxFiberCard T 4 ≤ 4`, dimension bound `|T| ≤ 6`, and `7 |T| ≤ 42 + 5 maxFiberCard T 4`.

## Source correspondence

* Section 3 (`L468–536`), Lemma 3.1, Equation (3) (`\label{ineq1}`, referred
  to as `(9)` in prose at `L532`): `threeZeroPairs`,
  `ncard_pairPowerSet_three_zero_of_sub_le_three`,
  `ncard_pairPowerSet_three_zero_of_sub_eq_four_ge`, `ncard_pairPowerSet_three_zero_of_sub_eq_five`,
  `maxFiberCard_four_le_four`, `ncard_le_six_of_three_zero`, `seven_mul_ncard_le_three_zero`,
  `zmod37TilingSet`, `isBallTilingSet_three_zero_zmod37`,
  `hasLatticeTiling_errorBall_three_three_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Explicit `n = 3` lattice tiling witness in `Multiplicative (ZMod 37)` -/

/-- Concrete three-element tiling subset `{1, 10, 26}` in `Multiplicative (ZMod 37)` witnessing a
lattice tiling of `ℤ³` by `𝓑(3, 2, 3, 0)`. -/
def zmod37TilingSet : Set (Multiplicative (ZMod 37)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd 10, Multiplicative.ofAdd 26}

theorem zmod37TilingSet_def :
    zmod37TilingSet =
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 10, Multiplicative.ofAdd 26} :=
  rfl

/-- `zmod37TilingSet` has cardinality `3`. -/
theorem zmod37TilingSet_ncard : zmod37TilingSet.ncard = 3 := by
  rw [zmod37TilingSet_def, Set.ncard_insert_of_notMem, Set.ncard_pair] <;> decide

private def zmod37Weights (i : Fin 3) : ZMod 37 :=
  if i = 0 then 1 else if i = 1 then 10 else 26

private def zmod37WitnessList : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 0, 3), (1, 0, 3), (2, 0, 3), (3, 0, 3),
   (0, 3, 2), (0, 2, 1), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (0, 1, 3), (0, 0, 2),
   (1, 0, 2), (2, 0, 2), (3, 0, 2), (0, 3, 1), (0, 2, 0), (1, 2, 0), (2, 2, 0), (3, 2, 0),
   (0, 2, 3), (0, 1, 2), (0, 0, 1), (1, 0, 1), (2, 0, 1), (3, 0, 1), (0, 3, 0), (1, 3, 0),
   (2, 3, 0), (3, 3, 0), (0, 3, 3), (0, 2, 2), (0, 1, 1)]

private def zmod37Witness (m : Fin 37) (i : Fin 3) : ℤ :=
  let t := zmod37WitnessList.getD m.1 (0, 0, 0)
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

private def zmod37EvalHom : Multiplicative (Fin 3 → ℤ) →* Multiplicative (ZMod 37) where
  toFun x :=
    Multiplicative.ofAdd
      ((Multiplicative.toAdd x 0 : ZMod 37) + 10 * (Multiplicative.toAdd x 1 : ZMod 37) +
        26 * (Multiplicative.toAdd x 2 : ZMod 37))
  map_one' := by change Multiplicative.ofAdd ((0 : ZMod 37) + 10 * 0 + 26 * 0) = 1; simp
  map_mul' x y := by
    change Multiplicative.ofAdd
      (((x.toAdd + y.toAdd) 0 : ZMod 37) + 10 * ((x.toAdd + y.toAdd) 1 : ZMod 37) +
        26 * ((x.toAdd + y.toAdd) 2 : ZMod 37)) =
      Multiplicative.ofAdd ((x.toAdd 0 : ZMod 37) + 10 * (x.toAdd 1 : ZMod 37) +
        26 * (x.toAdd 2 : ZMod 37)) *
      Multiplicative.ofAdd ((y.toAdd 0 : ZMod 37) + 10 * (y.toAdd 1 : ZMod 37) +
        26 * (y.toAdd 2 : ZMod 37))
    rw [← ofAdd_add]; congr 1; simp only [Pi.add_apply, Int.cast_add]; ring

private theorem zmod37Witness_spec :
    ∀ m : Fin 37,
      ((∀ i : Fin 3, -(0 : ℕ) ≤ zmod37Witness m i ∧ zmod37Witness m i ≤ (3 : ℕ)) ∧
        (Finset.univ.filter fun i : Fin 3 ↦ zmod37Witness m i ≠ 0).card ≤ 2) ∧
        zmod37EvalHom (Multiplicative.ofAdd (zmod37Witness m)) =
          Multiplicative.ofAdd (m.1 : ZMod 37) := by decide

private theorem zmod37EvalHom_bijective :
    Function.Bijective
      ((errorBall 3 2 3 0).domRestrict (fun x ↦ zmod37EvalHom (Multiplicative.ofAdd x))) := by
  let fG : Fintype (Multiplicative (ZMod 37)) := Fintype.ofEquiv (ZMod 37) Multiplicative.ofAdd
  let fB : Fintype (errorBall 3 2 3 0) := (finite_errorBall 3 2 3 0).fintype
  have hcard : Fintype.card (errorBall 3 2 3 0) = @Fintype.card _ fG := by
    have hcG : @Fintype.card _ fG = 37 := by
      rw [@Fintype.card_congr _ _ fG _ Multiplicative.ofAdd.symm, ZMod.card]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_errorBall_two, hcG]; decide
  refine (@Fintype.bijective_iff_surjective_and_card _ _ fB fG _).mpr ⟨fun g ↦ ?_, hcard⟩
  let m : Fin 37 := ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩
  obtain ⟨hmem, heq⟩ := zmod37Witness_spec m
  refine ⟨⟨zmod37Witness m, mem_errorBall.mpr hmem⟩, heq.trans (Multiplicative.toAdd.injective ?_)⟩
  simp [m]

/-- There exists a lattice tiling of `ℤ³` by the two-coordinate error ball `𝓑(3, 2, 3, 0)`. -/
theorem hasLatticeTiling_errorBall_three_three_zero : HasLatticeTiling (errorBall 3 2 3 0) :=
  hasLatticeTiling_of_bijective zmod37EvalHom zmod37EvalHom_bijective

/-- Every vector in `errorBall n 2 k₁ 0` has Hamming weight `0`, `1`, or `2` with nonzero entries
in `puncturedIcc 0 k₁`. -/
theorem mem_errorBall_two_cases {n k₁ : ℕ} {a : Fin n → ℤ} (ha : a ∈ errorBall n 2 k₁ 0) :
    a = 0 ∨ (∃ p : Fin n, a = Pi.single p (a p) ∧ a p ∈ puncturedIcc 0 k₁) ∨
    (∃ u v : Fin n, u ≠ v ∧ a = Pi.single u (a u) + Pi.single v (a v) ∧
      a u ∈ puncturedIcc 0 k₁ ∧ a v ∈ puncturedIcc 0 k₁) := by
  obtain ⟨hbnd, hwt⟩ := mem_errorBall.mp ha
  rcases (by omega : hammingNorm a = 0 ∨ hammingNorm a = 1 ∨ hammingNorm a = 2) with h0 | h1 | h2
  · exact Or.inl (hammingNorm_eq_zero.mp h0)
  · right; left; rw [hammingNorm_eq_card_filter, Finset.card_eq_one] at h1; obtain ⟨p, hp⟩ := h1
    have hap : a p ≠ 0 :=
      (Finset.mem_filter.mp (by simp [hp] : p ∈ Finset.univ.filter fun j : Fin n ↦ a j ≠ 0)).2
    refine ⟨p, ?_, mem_puncturedIcc.mpr ⟨(hbnd p).1, (hbnd p).2, hap⟩⟩
    ext j; by_cases hjp : j = p
    · subst hjp; simp
    · rw [Pi.single_eq_of_ne hjp]; by_contra haj
      exact hjp (Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩))
  · right; right; rw [hammingNorm_eq_card_filter, Finset.card_eq_two] at h2
    obtain ⟨u, v, huv, hsupp⟩ := h2
    have hau : a u ≠ 0 :=
      (Finset.mem_filter.mp (by simp [hsupp] : u ∈ Finset.univ.filter fun j : Fin n ↦ a j ≠ 0)).2
    have hav : a v ≠ 0 :=
      (Finset.mem_filter.mp (by simp [hsupp] : v ∈ Finset.univ.filter fun j : Fin n ↦ a j ≠ 0)).2
    refine ⟨u, v, huv, ?_, mem_puncturedIcc.mpr ⟨(hbnd u).1, (hbnd u).2, hau⟩,
      mem_puncturedIcc.mpr ⟨(hbnd v).1, (hbnd v).2, hav⟩⟩
    ext j; by_cases hju : j = u
    · subst hju; simp [Pi.single_eq_of_ne huv]
    · by_cases hjv : j = v
      · subst hjv; simp [Pi.single_eq_of_ne hju]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv, add_zero]
        by_contra haj
        have hm := Finset.mem_insert.mp
          (hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩ : j ∈ ({u, v} : Finset (Fin n)))
        rcases hm with rfl | hm'
        exacts [hju rfl, hjv (Finset.mem_singleton.mp hm')]

/-- `zmod37TilingSet` satisfies `IsBallTilingSet 3 0` in `Multiplicative (ZMod 37)`. -/
theorem isBallTilingSet_three_zero_zmod37 : IsBallTilingSet 3 0 zmod37TilingSet := by
  let I := puncturedIcc 0 3
  let fG : Fintype (Multiplicative (ZMod 37)) := Fintype.ofEquiv (ZMod 37) Multiplicative.ofAdd
  have hinj := Set.injOn_iff_injective.mpr zmod37EvalHom_bijective.1
  have hsingle : ∀ (p : Fin 3) (i : ℤ),
      zmod37EvalHom (Multiplicative.ofAdd (Pi.single p i)) =
        Multiplicative.ofAdd (zmod37Weights p) ^ i := fun p i ↦ by
    fin_cases p <;> simp [zmod37EvalHom, zmod37Weights, ← ofAdd_zsmul, zsmul_eq_mul, mul_comm]
  have hrange : Set.range (fun p : Fin 3 ↦ Multiplicative.ofAdd (zmod37Weights p)) =
      zmod37TilingSet := by
    ext x; simp only [Set.mem_range, zmod37TilingSet_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨p, rfl⟩; fin_cases p <;> simp [zmod37Weights], ?_⟩
    rintro (rfl | rfl | rfl)
    exacts [⟨0, by simp [zmod37Weights]⟩, ⟨1, by simp [zmod37Weights]⟩,
      ⟨2, by simp [zmod37Weights]⟩]
  have h1m : ∀ (p : Fin 3) {i : ℤ}, i ∈ I → Pi.single p i ∈ errorBall 3 2 3 0 := by
    intro p i hi; obtain ⟨hlo, hhi, hi0⟩ := mem_puncturedIcc.mp hi
    refine ⟨fun m ↦ ?_, by rw [hammingNorm_single p hi0]; omega⟩
    by_cases hmp : m = p
    · subst hmp; simpa using ⟨hlo, hhi⟩
    · simp [Pi.single_eq_of_ne hmp]
  have h2m : ∀ {p q : Fin 3}, p ≠ q → ∀ {i j : ℤ}, i ∈ I → j ∈ I →
      Pi.single p i + Pi.single q j ∈ errorBall 3 2 3 0 := by
    intro p q hpq i j hi hj
    obtain ⟨hilo, hihi, hi0⟩ := mem_puncturedIcc.mp hi
    obtain ⟨hjlo, hjhi, hj0⟩ := mem_puncturedIcc.mp hj
    refine ⟨fun m ↦ ?_, by rw [hammingNorm_single_add_single hpq hi0 hj0]⟩
    by_cases hmp : m = p
    · subst hmp; simpa [Pi.single_eq_of_ne hpq] using ⟨hilo, hihi⟩
    · by_cases hmq : m = q
      · subst hmq; simpa [Pi.single_eq_of_ne hmp] using ⟨hjlo, hjhi⟩
      · simp [Pi.single_eq_of_ne hmp, Pi.single_eq_of_ne hmq]
  refine ⟨@Fintype.finite _ fG, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcG : @Fintype.card _ fG = 37 := by
      rw [@Fintype.card_congr _ _ fG _ Multiplicative.ofAdd.symm, ZMod.card]
    rw [@Nat.card_eq_fintype_card _ fG, hcG, zmod37TilingSet_ncard]; decide
  · rintro i hi ⟨_, hmem, heq⟩; dsimp only at heq; rw [← hrange] at hmem; obtain ⟨p, rfl⟩ := hmem
    have hp0 := congr_fun (hinj (h1m p hi) (zero_mem_errorBall 3 2 3 0)
      (by dsimp only; rw [hsingle, heq, ofAdd_zero, map_one])) p
    simp [(mem_puncturedIcc.mp hi).2.2] at hp0
  · rintro i hi j hj _ ⟨_, hmem₁, _, hmem₂, hne, heq⟩
    rw [← hrange] at hmem₁ hmem₂; obtain ⟨p₁, rfl⟩ := hmem₁; obtain ⟨p₂, rfl⟩ := hmem₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
    have hp0 := congr_fun (hinj (h2m hpne hi hj) (zero_mem_errorBall 3 2 3 0)
      (by dsimp only; rw [ofAdd_add, map_mul, hsingle, hsingle, heq, ofAdd_zero, map_one])) p₁
    simp [Pi.single_eq_of_ne hpne, (mem_puncturedIcc.mp hi).2.2] at hp0
  · intro i hi j hj hij; rw [Set.disjoint_left]
    rintro _ ⟨_, hmem₁, rfl⟩ ⟨_, hmem₂, heq⟩; dsimp only at heq; rw [← hrange] at hmem₁ hmem₂
    obtain ⟨p₁, rfl⟩ := hmem₁; obtain ⟨p₂, rfl⟩ := hmem₂
    have hp12 := hinj (h1m p₁ hi) (h1m p₂ hj) (by dsimp only; rw [hsingle, hsingle, heq])
    by_cases hp : p₁ = p₂
    · subst hp; have hv := congr_fun hp12 p₁; simp only [Pi.single_eq_same] at hv; exact hij hv
    · have hv := congr_fun hp12 p₁; simp [Pi.single_eq_of_ne hp, (mem_puncturedIcc.mp hi).2.2] at hv
  · intro l hl i hi j hj _; rw [Set.disjoint_left]
    rintro _ ⟨_, hmem, rfl⟩ ⟨_, hmem₁, _, hmem₂, hne, heq⟩
    dsimp only at heq; rw [← hrange] at hmem hmem₁ hmem₂
    obtain ⟨p, rfl⟩ := hmem; obtain ⟨p₁, rfl⟩ := hmem₁; obtain ⟨p₂, rfl⟩ := hmem₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
    have hw := congr_arg hammingNorm (hinj (h1m p hl) (h2m hpne hi hj)
      (by dsimp only; rw [ofAdd_add, map_mul, hsingle, hsingle, hsingle, heq]))
    rw [hammingNorm_single p (mem_puncturedIcc.mp hl).2.2,
      hammingNorm_single_add_single hpne (mem_puncturedIcc.mp hi).2.2
        (mem_puncturedIcc.mp hj).2.2] at hw; omega
  · intro i₁ hi₁ j₁ hj₁ _ i₂ hi₂ j₂ hj₂ _ hpair; rw [Set.disjoint_left]
    rintro _ ⟨_, hmem₁, _, hmem₂, hne₁, rfl⟩ ⟨_, hmem₃, _, hmem₄, hne₂, heq⟩
    rw [← hrange] at hmem₁ hmem₂ hmem₃ hmem₄
    obtain ⟨p₁, rfl⟩ := hmem₁; obtain ⟨q₁, rfl⟩ := hmem₂
    obtain ⟨p₂, rfl⟩ := hmem₃; obtain ⟨q₂, rfl⟩ := hmem₄
    have hpq₁ : p₁ ≠ q₁ := fun h ↦ hne₁ (by subst h; rfl)
    have hpq₂ : p₂ ≠ q₂ := fun h ↦ hne₂ (by subst h; rfl)
    have hp12 := hinj (h2m hpq₁ hi₁ hj₁) (h2m hpq₂ hi₂ hj₂)
      (by dsimp only; simp only [ofAdd_add, map_mul, hsingle, heq])
    have hi₁0 : i₁ ≠ 0 := (mem_puncturedIcc.mp hi₁).2.2
    have hj₁0 : j₁ ≠ 0 := (mem_puncturedIcc.mp hj₁).2.2
    have hvp₁ := congr_fun hp12 p₁; have hvq₁ := congr_fun hp12 q₁
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq₁,
      Pi.single_eq_of_ne hpq₁.symm, add_zero, zero_add] at hvp₁ hvq₁
    by_cases hp₁₂ : p₁ = p₂
    · subst hp₁₂; rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq₂, add_zero] at hvp₁
      have hq₁₂ : q₁ = q₂ := by
        by_contra hqne; rw [Pi.single_eq_of_ne hpq₁.symm, Pi.single_eq_of_ne hqne, add_zero] at hvq₁
        exact hj₁0 hvq₁
      subst hq₁₂; rw [Pi.single_eq_of_ne hpq₁.symm, Pi.single_eq_same, zero_add] at hvq₁
      exact hpair (Prod.ext hvp₁ hvq₁)
    · have hp₁q₂ : p₁ = q₂ := by
        by_contra hpne; rw [Pi.single_eq_of_ne hp₁₂, Pi.single_eq_of_ne hpne, add_zero] at hvp₁
        exact hi₁0 hvp₁
      subst hp₁q₂; rw [Pi.single_eq_of_ne hp₁₂, Pi.single_eq_same, zero_add] at hvp₁
      have hq₁p₂ : q₁ = p₂ := by
        by_contra hqne; rw [Pi.single_eq_of_ne hqne, Pi.single_eq_of_ne hpq₁.symm, add_zero] at hvq₁
        exact hj₁0 hvq₁
      subst hq₁p₂; rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq₁.symm, add_zero] at hvq₁
      exact hpair (Prod.ext (by omega) (by omega))
  · ext x; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      Finset.mem_filter]
    obtain ⟨⟨a, ha⟩, rfl⟩ := zmod37EvalHom_bijective.2 x
    rw [Set.domRestrict_apply]; dsimp only
    rcases mem_errorBall_two_cases ha with rfl | ⟨p, ha_eq, hpI⟩ | ⟨u, v, huv, ha_eq, huI, hvI⟩
    · left; left; simp
    · left; right; exact ⟨a p, hpI, Multiplicative.ofAdd (zmod37Weights p),
        hrange ▸ ⟨p, rfl⟩, by dsimp only; rw [← hsingle, ← ha_eq]⟩
    · right
      have hne_w : Multiplicative.ofAdd (zmod37Weights u) ≠
          Multiplicative.ofAdd (zmod37Weights v) := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
      rcases le_total (a u) (a v) with hle | hle
      · exact ⟨a u, huI, a v, ⟨hvI, hle⟩, Multiplicative.ofAdd (zmod37Weights u),
          hrange ▸ ⟨u, rfl⟩, Multiplicative.ofAdd (zmod37Weights v), hrange ▸ ⟨v, rfl⟩,
          hne_w, by rw [← hsingle, ← hsingle, ← map_mul, ← ofAdd_add, ← ha_eq]⟩
      · exact ⟨a v, hvI, a u, ⟨huI, hle⟩, Multiplicative.ofAdd (zmod37Weights v),
          hrange ▸ ⟨v, rfl⟩, Multiplicative.ofAdd (zmod37Weights u), hrange ▸ ⟨u, rfl⟩,
          hne_w.symm, by rw [← hsingle, ← hsingle, ← map_mul, ← ofAdd_add, add_comm, ← ha_eq]⟩

/-! ### 2. Index set `threeZeroPairs` and pairwise power-set bounds -/

/-- The eight-element index set `𝒳 = {(i, j) | i ∈ [-3, -1], j ∈ [1, 3], j - i ≤ 5}` used in
the analysis of `𝓑(n, 2, 3, 0)`. -/
def threeZeroPairs : Finset (ℤ × ℤ) :=
  {(-3, 1), (-3, 2), (-2, 1), (-2, 2), (-2, 3), (-1, 1), (-1, 2), (-1, 3)}

theorem threeZeroPairs_def :
    threeZeroPairs = {(-3, 1), (-3, 2), (-2, 1), (-2, 2), (-2, 3), (-1, 1), (-1, 2), (-1, 3)} :=
  rfl

@[simp]
theorem mem_threeZeroPairs_iff {p : ℤ × ℤ} :
    p ∈ threeZeroPairs ↔ -3 ≤ p.1 ∧ p.1 ≤ -1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3 ∧ p.2 - p.1 ≤ 5 := by
  rcases p with ⟨i, j⟩
  simp only [threeZeroPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- `threeZeroPairs` has `8` elements. -/
theorem card_threeZeroPairs : threeZeroPairs.card = 8 := by decide

private theorem threeZeroPairs_fst_mem {p : ℤ × ℤ} (hp : p ∈ threeZeroPairs) :
    p.1 ∈ puncturedIcc (-3) 0 := by rw [mem_threeZeroPairs_iff] at hp; rw [mem_puncturedIcc]; omega

private theorem threeZeroPairs_snd_mem {p : ℤ × ℤ} (hp : p ∈ threeZeroPairs) :
    p.2 ∈ puncturedIcc 0 3 := by rw [mem_threeZeroPairs_iff] at hp; rw [mem_puncturedIcc]; omega

private theorem two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private theorem two_mul_card_three_zero {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet 3 0 T) :
    2 * Nat.card G = 2 + 6 * T.ncard + 9 * (T.ncard * (T.ncard - 1)) := by
  have hc := h.card_group; rw [← two_mul_choose_two_eq T.ncard]; omega

private theorem coprime_three_card_of_three_zero {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet 3 0 T) : Nat.Coprime 3 (Nat.card G) := by
  refine Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_; have hc := h.card_group; omega

private theorem coprime_prime_card_of_mod_ne {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet 3 0 T) {p : ℕ} (hp : p.Prime)
    (hmod : ∀ r < p, (2 + 6 * r + 9 * (r * ((r + (p - 1)) % p) % p)) % p ≠ 0) :
    Nat.Coprime p (Nat.card G) := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have h2c := two_mul_card_three_zero h
  have h0mod : (2 * Nat.card G) % p = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hdvd 2)
  rw [h2c] at h0mod; set n := T.ncard; have hp2 : 2 ≤ p := hp.two_le
  rcases eq_or_ne n 0 with hn0 | hn0
  · rw [hn0] at h2c; have hc1 : Nat.card G = 1 := by omega
    rw [hc1] at hdvd; exact absurd (Nat.dvd_one.mp hdvd) (by omega)
  · have hsub : (n - 1) % p = (n % p + (p - 1)) % p := by
      rw [Nat.mod_add_mod, show n + (p - 1) = (n - 1) + p by omega, Nat.add_mod_right]
    have h1 : (2 + 6 * n + 9 * (n * (n - 1))) % p =
        (2 + 6 * (n % p) + 9 * (n % p * ((n % p + (p - 1)) % p) % p)) % p := by
      rw [Nat.add_mod, Nat.add_mod 2, Nat.mul_mod 6, Nat.mul_mod 9, Nat.mul_mod n (n - 1), hsub]
      conv_rhs => rw [Nat.add_mod, Nat.add_mod 2, Nat.mul_mod 6, Nat.mul_mod 9]
      simp only [Nat.mod_mod]
    exact hmod (n % p) (Nat.mod_lt n hp.pos) (h1 ▸ h0mod)

private theorem coprime_five_card_of_three_zero {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet 3 0 T) : Nat.Coprime 5 (Nat.card G) :=
  coprime_prime_card_of_mod_ne h Nat.prime_five fun r hr ↦ by interval_cases r <;> decide

private theorem coprime_nineteen_card_of_three_zero {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet 3 0 T) : Nat.Coprime 19 (Nat.card G) :=
  coprime_prime_card_of_mod_ne h (by decide) fun r hr ↦ by interval_cases r <;> decide

namespace IsBallTilingSet

section ThreeZeroBounds

variable {G : Type*} [CommGroup G] {T : Set G}

/-- For `(i, j) ∈ threeZeroPairs` with `j - i ≤ 3`,
`(pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard`. -/
theorem ncard_pairPowerSet_three_zero_of_sub_le_three (h : IsBallTilingSet 3 0 T)
    {i j : ℤ} (hp : (i, j) ∈ threeZeroPairs) (hle : j - i ≤ 3) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard := by
  have hp' := mem_threeZeroPairs_iff.mp hp
  exact h.ncard_pairPowerSet_eq_of_sub_le (threeZeroPairs_fst_mem hp)
    (threeZeroPairs_snd_mem hp) (by omega) hle

/-- For `(i, j) ∈ threeZeroPairs` with `j - i = 4`,
`(pairPowerSet T i j).ncard + ((maxFiberCard T 4 - 1) * T.ncard) / 2 +
(if -i = j then 2 else 1) * psi T 4 (-i) j ≥ T.ncard ^ 2 - T.ncard`. -/
theorem ncard_pairPowerSet_three_zero_of_sub_eq_four_ge (h : IsBallTilingSet 3 0 T)
    {i j : ℤ} (hp : (i, j) ∈ threeZeroPairs) (heq : j - i = 4) :
    (pairPowerSet T i j).ncard + ((maxFiberCard T 4 - 1) * T.ncard) / 2 +
      (if -i = j then 2 else 1) * psi T 4 (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  simpa using h.ncard_pairPowerSet_ge_of_eq_succ (threeZeroPairs_fst_mem hp)
    (threeZeroPairs_snd_mem hp) (by omega : j - i = (3 : ℤ) + (0 : ℤ) + 1)

/-- For `(i, j) ∈ threeZeroPairs` with `j - i = 5`,
`(pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard - psi T 5 (-i) j`. -/
theorem ncard_pairPowerSet_three_zero_of_sub_eq_five (h : IsBallTilingSet 3 0 T)
    {i j : ℤ} (hp : (i, j) ∈ threeZeroPairs) (heq : j - i = 5) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard - psi T 5 (-i) j := by
  have hp' := mem_threeZeroPairs_iff.mp hp
  have hcop5 : Nat.Coprime (j - i).natAbs (Nat.card G) := by
    rw [show (j - i).natAbs = 5 by omega]; exact coprime_five_card_of_three_zero h
  have hcop19 : Nat.Coprime (i ^ 2 - i * j + j ^ 2).natAbs (Nat.card G) := by
    have h19 : (i ^ 2 - i * j + j ^ 2).natAbs = 19 := by
      rcases (by omega : (i = -3 ∧ j = 2) ∨ (i = -2 ∧ j = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        decide
    rw [h19]; exact coprime_nineteen_card_of_three_zero h
  have hne : -i ≠ j := by omega
  simpa [heq, hne] using h.ncard_pairPowerSet_eq_of_coprime (threeZeroPairs_fst_mem hp)
    (threeZeroPairs_snd_mem hp) (Or.inr hcop5) hcop19

/-! ### 3. Fiber bound at `m = 4`, inequality `7 |T| ≤ 42 + 5 C`, and `|T| ≤ 6` -/

private theorem eq_or_swap_of_pair_eq {α : Type*} {a b c d : α} (hab : a ≠ b)
    (hset : ({a, b} : Set α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm1 : a ∈ ({c, d} : Set α) := hset ▸ by simp
  have hm2 : b ∈ ({c, d} : Set α) := hset ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp_all

private theorem ncard_two_torsion_mul_le (h : IsBallTilingSet 3 0 T) :
    {a : G | a ^ (2 : ℤ) = 1}.ncard * (1 + T.ncard + T.ncard.choose 2) ≤ Nat.card G := by
  have hG : Finite G := h.finite_group
  have h1I : (1 : ℤ) ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
  have h2I : (2 : ℤ) ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
  let H : Set G := {a : G | a ^ (2 : ℤ) = 1}
  let B : Set G := ({1} : Set G) ∪ powerSet T 1 ∪ pairPowerSet T 1 1
  have hd1 : Disjoint ({1} : Set G) (powerSet T 1) :=
    Set.disjoint_singleton_left.mpr (h.one_notMem_powerSet h1I)
  have hd2 : Disjoint (({1} : Set G) ∪ powerSet T 1) (pairPowerSet T 1 1) := by
    rw [Set.disjoint_left]; rintro x (rfl | hx1) hx2
    exacts [h.one_notMem_pairPowerSet h1I h1I hx2,
      Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet h1I h1I h1I) hx1 hx2]
  have hB_card : B.ncard = 1 + T.ncard + T.ncard.choose 2 := by
    dsimp only [B]; rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_singleton, h.ncard_powerSet h1I, h.ncard_pairPowerSet_diag h1I]
  have hinj : Set.InjOn (fun p : G × G ↦ p.1 * p.2) (H ×ˢ B) := by
    rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ heq
    dsimp only [H] at ha₁ ha₂; dsimp only at heq
    have hb_sq : b₁ ^ (2 : ℤ) = b₂ ^ (2 : ℤ) := by
      calc b₁ ^ (2 : ℤ) = (a₁ * b₁) ^ (2 : ℤ) := by rw [mul_zpow, ha₁, one_mul]
        _ = (a₂ * b₂) ^ (2 : ℤ) := by rw [heq]
        _ = b₂ ^ (2 : ℤ) := by rw [mul_zpow, ha₂, one_mul]
    have b_pow : ∀ b ∈ B, (b = 1 ∧ b ^ (2 : ℤ) = 1) ∨
        (∃ g ∈ T, b = g ^ (1 : ℤ) ∧ b ^ (2 : ℤ) ∈ powerSet T 2) ∨
        (∃ g ∈ T, ∃ g' ∈ T, g ≠ g' ∧ b = g ^ (1 : ℤ) * g' ^ (1 : ℤ) ∧
          b ^ (2 : ℤ) ∈ pairPowerSet T 2 2) := by
      rintro b ((rfl | ⟨g, hg, rfl⟩) | ⟨g, hg, g', hg', hne, rfl⟩)
      · exact Or.inl ⟨rfl, one_zpow 2⟩
      · refine Or.inr (Or.inl ⟨g, hg, rfl, g, hg, ?_⟩); dsimp only; rw [← zpow_mul]; rfl
      · refine Or.inr (Or.inr ⟨g, hg, g', hg', hne, rfl, g, hg, g', hg', hne, ?_⟩)
        rw [mul_zpow, ← zpow_mul, ← zpow_mul]; rfl
    have hb_eq : b₁ = b₂ := by
      rcases b_pow b₁ hb₁ with
        ⟨rfl, h1⟩ | ⟨g₁, hg₁, rfl, hm₁⟩ | ⟨g₁, hg₁, g₁', hg₁', hne₁, rfl, hm₁⟩ <;>
        rcases b_pow b₂ hb₂ with
        ⟨rfl, h2⟩ | ⟨g₂, hg₂, rfl, hm₂⟩ | ⟨g₂, hg₂, g₂', hg₂', hne₂, rfl, hm₂⟩
      · rfl
      · exact absurd (h1 ▸ hb_sq ▸ hm₂) (h.one_notMem_powerSet h2I)
      · exact absurd (h1 ▸ hb_sq ▸ hm₂) (h.one_notMem_pairPowerSet h2I h2I)
      · exact absurd (h2 ▸ hb_sq.symm ▸ hm₁) (h.one_notMem_powerSet h2I)
      · rw [h.injOn_zpow h2I hg₁ hg₂ (by simpa [← zpow_mul] using hb_sq)]
      · exact False.elim
          (Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet h2I h2I h2I) hm₁ (hb_sq ▸ hm₂))
      · exact absurd (h2 ▸ hb_sq.symm ▸ hm₁) (h.one_notMem_pairPowerSet h2I h2I)
      · exact False.elim
          (Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet h2I h2I h2I)
            hm₂ (hb_sq.symm ▸ hm₁))
      · simp only [zpow_one] at hb_sq
        rcases eq_or_swap_of_pair_eq hne₁ (h.pairPowerSet_inj_unordered h2I hg₁ hg₁' hg₂ hg₂'
          hne₁ hne₂ (by rw [← mul_zpow, ← mul_zpow, hb_sq])) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, mul_comm _ _]
    subst hb_eq; exact Prod.ext (mul_right_cancel heq) rfl
  rw [← hB_card, ← Set.ncard_prod, ← hinj.ncard_image, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

private theorem ncard_two_torsion_le_eight (h : IsBallTilingSet 3 0 T) :
    {a : G | a ^ (2 : ℤ) = 1}.ncard ≤ 8 := by
  have hprod_le := ncard_two_torsion_mul_le h
  have h2c := two_mul_card_three_zero h; have h2ch := two_mul_choose_two_eq T.ncard
  have h2prod : {a : G | a ^ (2 : ℤ) = 1}.ncard * (2 + 2 * T.ncard + T.ncard * (T.ncard - 1)) ≤
      2 + 6 * T.ncard + 9 * (T.ncard * (T.ncard - 1)) := by
    have : {a : G | a ^ (2 : ℤ) = 1}.ncard * (2 + 2 * T.ncard + T.ncard * (T.ncard - 1)) =
        2 * ({a : G | a ^ (2 : ℤ) = 1}.ncard * (1 + T.ncard + T.ncard.choose 2)) := by
      rw [← h2ch]; ring
    omega
  by_contra hgt; change ¬{a : G | a ^ (2 : ℤ) = 1}.ncard ≤ 8 at hgt
  have := Nat.mul_le_mul_right (2 + 2 * T.ncard + T.ncard * (T.ncard - 1))
    (by omega : 9 ≤ {a : G | a ^ (2 : ℤ) = 1}.ncard)
  omega

private theorem maxFiberCard_le_of_forall_mem (m : ℤ) {B : ℕ}
    (hB : ∀ g ∈ T, {x ∈ T | g ^ m = x ^ m}.ncard ≤ B) : maxFiberCard T m ≤ B := by
  rw [maxFiberCard_def]
  rcases Set.eq_empty_or_nonempty T with rfl | ⟨g₀, hg₀⟩
  · have hemp : Set.range (fun g : (∅ : Set G) ↦
        {x ∈ (∅ : Set G) | g.1 ^ m = x ^ m}.ncard) = ∅ := by ext x; simp
    rw [hemp, csSup_empty]; exact Nat.zero_le B
  · refine csSup_le ⟨_, ⟨⟨g₀, hg₀⟩, rfl⟩⟩ ?_; rintro _ ⟨⟨g, hg⟩, rfl⟩; exact hB g hg

/-- For `IsBallTilingSet 3 0 T`, the maximum `4`-th power fiber cardinality `maxFiberCard T 4`
is at most `4`. -/
theorem maxFiberCard_four_le_four (h : IsBallTilingSet 3 0 T) : maxFiberCard T 4 ≤ 4 := by
  classical
  have hG : Finite G := h.finite_group
  have h2I : (2 : ℤ) ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
  have hH8 := ncard_two_torsion_le_eight h
  let H : Set G := {a : G | a ^ (2 : ℤ) = 1}
  refine maxFiberCard_le_of_forall_mem 4 fun g hg ↦ ?_
  let F : Set G := {x ∈ T | g ^ (4 : ℤ) = x ^ (4 : ℤ)}
  set PF : Finset G := (h.finite_set.subset (fun x (hx : x ∈ F) ↦ hx.1)).toFinset
  have hPF_card : PF.card = F.ncard := by rw [← Set.ncard_coe_finset]; simp [PF]
  have memF : ∀ {x : G}, x ∈ PF → x ∈ T ∧ g ^ (4 : ℤ) = x ^ (4 : ℤ) :=
    fun hx ↦ (Set.Finite.mem_toFinset _).mp hx
  let ψ : G → G := fun x ↦ x ^ (2 : ℤ) * (g ^ (2 : ℤ))⁻¹
  set FH : Finset G := (Set.toFinite H).toFinset
  have hFH_card : FH.card ≤ 8 := by rw [← Set.ncard_coe_finset]; simpa [FH, H] using hH8
  have hsub : PF.offDiag ⊆ FH.biUnion fun y ↦ PF.offDiag.filter fun q ↦ ψ q.1 * ψ q.2 = y := by
    intro ⟨x, y⟩ hxy; obtain ⟨hxP, hyP, _⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨_, hxg⟩ := memF hxP; obtain ⟨_, hyg⟩ := memF hyP
    refine Finset.mem_biUnion.mpr ⟨ψ x * ψ y, (Set.Finite.mem_toFinset _).mpr ?_,
      Finset.mem_filter.mpr ⟨hxy, rfl⟩⟩
    change (ψ x * ψ y) ^ (2 : ℤ) = 1; dsimp only [ψ]
    calc (x ^ (2 : ℤ) * (g ^ (2 : ℤ))⁻¹ * (y ^ (2 : ℤ) * (g ^ (2 : ℤ))⁻¹)) ^ (2 : ℤ)
        = (x ^ (2 : ℤ)) ^ (2 : ℤ) * ((g ^ (2 : ℤ)) ^ (2 : ℤ))⁻¹ *
            ((y ^ (2 : ℤ)) ^ (2 : ℤ) * ((g ^ (2 : ℤ)) ^ (2 : ℤ))⁻¹) := by
          rw [mul_zpow, mul_zpow, mul_zpow, inv_zpow]
      _ = x ^ (4 : ℤ) * (g ^ (4 : ℤ))⁻¹ * (y ^ (4 : ℤ) * (g ^ (4 : ℤ))⁻¹) := by
          simp only [← zpow_mul]; rfl
      _ = 1 := by rw [← hxg, ← hyg]; simp
  have hfib : ∀ y ∈ FH, (PF.offDiag.filter fun q ↦ ψ q.1 * ψ q.2 = y).card ≤ 2 := by
    intro y _
    rcases (PF.offDiag.filter fun q ↦ ψ q.1 * ψ q.2 = y).eq_empty_or_nonempty with
      hemp | ⟨⟨x₀, y₀⟩, hq₀⟩
    · simp [hemp]
    · obtain ⟨hq₀', hy₀⟩ := Finset.mem_filter.mp hq₀
      obtain ⟨hx₀P, hy₀P, hne₀⟩ := Finset.mem_offDiag.mp hq₀'
      refine (Finset.card_le_card (t := ({(x₀, y₀), (y₀, x₀)} : Finset (G × G))) ?_).trans
        Finset.card_le_two
      rintro ⟨x, y'⟩ hq; obtain ⟨hq', hy⟩ := Finset.mem_filter.mp hq
      obtain ⟨hxP, hy'P, hne⟩ := Finset.mem_offDiag.mp hq'
      have hmul2 : x ^ (2 : ℤ) * y' ^ (2 : ℤ) = x₀ ^ (2 : ℤ) * y₀ ^ (2 : ℤ) :=
        mul_right_cancel (b := (g ^ (2 : ℤ))⁻¹ * (g ^ (2 : ℤ))⁻¹)
          (by calc _ = ψ x * ψ y' := by dsimp only [ψ]; ac_rfl
            _ = ψ x₀ * ψ y₀ := hy.trans hy₀.symm
            _ = _ := by dsimp only [ψ]; ac_rfl)
      rcases eq_or_swap_of_pair_eq hne (h.pairPowerSet_inj_unordered h2I (memF hxP).1
        (memF hy'P).1 (memF hx₀P).1 (memF hy₀P).1 hne hne₀ hmul2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
  have hle : PF.offDiag.card ≤ 2 * FH.card :=
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ((Finset.sum_le_sum hfib).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
  have hsub_eq : F.ncard * F.ncard - F.ncard = F.ncard * (F.ncard - 1) := by
    cases F.ncard <;> simp [Nat.mul_succ]
  rw [Finset.offDiag_card, hPF_card, hsub_eq] at hle
  by_contra hgt; change ¬F.ncard ≤ 4 at hgt
  have := Nat.mul_le_mul (by omega : 5 ≤ F.ncard) (by omega : 4 ≤ F.ncard - 1); omega

private def pairsList {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b ↦ (a, b)) ++ pairsList l

private theorem ncard_biUnion_list_le {α β : Type*} [DecidableEq α]
    (l : List α) (f : α → Set β) :
    (⋃ a ∈ l.toFinset, f a).ncard ≤ (l.map fun a ↦ (f a).ncard).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,
      show (⋃ x ∈ insert a l.toFinset, f x) = f a ∪ ⋃ x ∈ l.toFinset, f x by ext y; simp,
      List.map_cons, List.sum_cons]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_ncard_le_ncard_biUnion_add_pairsList {α β : Type*}
    [DecidableEq α] [Finite β] (l : List α) (hnd : l.Nodup) (f : α → Set β) :
    (l.map fun a ↦ (f a).ncard).sum ≤
      (⋃ a ∈ l.toFinset, f a).ncard +
        ((pairsList l).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum := by
  induction l with
  | nil => simp [pairsList]
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have hdiff := Set.ncard_union_add_ncard_inter (f a) (⋃ x ∈ l.toFinset, f x)
      (Set.toFinite _) (Set.toFinite _)
    have hinter : (f a ∩ ⋃ x ∈ l.toFinset, f x).ncard ≤
        (l.map fun x ↦ (f a ∩ f x).ncard).sum := by
      rw [show (f a ∩ ⋃ x ∈ l.toFinset, f x) = ⋃ x ∈ l.toFinset, (f a ∩ f x) by ext y; simp]
      exact ncard_biUnion_list_le l (fun x ↦ f a ∩ f x)
    rw [List.toFinset_cons,
      show (⋃ x ∈ insert a l.toFinset, f x) = f a ∪ ⋃ x ∈ l.toFinset, f x by ext y; simp,
      List.map_cons, List.sum_cons, pairsList, List.map_append, List.sum_append]
    have hmap_eq : (l.map (fun b ↦ (a, b))).map (fun pq ↦ (f pq.1 ∩ f pq.2).ncard) =
        l.map (fun x ↦ (f a ∩ f x).ncard) := by simp
    calc (f a).ncard + (l.map fun a ↦ (f a).ncard).sum
        ≤ (f a).ncard + ((⋃ a ∈ l.toFinset, f a).ncard +
            ((pairsList l).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum) :=
          Nat.add_le_add_left (ih hnd.2) _
      _ = ((f a).ncard + (⋃ x ∈ l.toFinset, f x).ncard) +
            ((pairsList l).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum := by ac_rfl
      _ = ((f a ∪ ⋃ x ∈ l.toFinset, f x).ncard + (f a ∩ ⋃ x ∈ l.toFinset, f x).ncard) +
            ((pairsList l).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum := by rw [hdiff]
      _ ≤ ((f a ∪ ⋃ x ∈ l.toFinset, f x).ncard +
            ((l.map fun b ↦ (a, b)).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum) +
            ((pairsList l).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum := by
          rw [hmap_eq]; exact Nat.add_le_add_right (Nat.add_le_add_left hinter _) _
      _ = (f a ∪ ⋃ x ∈ l.toFinset, f x).ncard +
            (((l.map fun b ↦ (a, b)).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum +
             ((pairsList l).map fun pq ↦ (f pq.1 ∩ f pq.2).ncard).sum) := by ac_rfl

private noncomputable def threeZeroInterBound (T : Set G) (p q : ℤ × ℤ) : ℕ :=
  let l := p.2 - q.1; let m := q.2 - p.1
  (if 4 ≤ l then (if -p.1 = q.2 then 2 else 1) * psi T l (-p.1) q.2 else 0) +
    (if 4 ≤ m then (if -q.1 = p.2 then 2 else 1) * psi T m (-q.1) p.2 else 0) +
    (if 4 ≤ l ∧ m ≤ 3 then psiPow T l m else 0) +
    (if m = 4 ∧ l = 4 then (maxFiberCard T 4 - 1) * T.ncard else 0) +
    (if m = 4 ∧ 5 ≤ l then T.ncard else 0)

private theorem ncard_finset_biUnion_le_mul {α β : Type*} [DecidableEq β]
    (S : Finset α) (Fg : α → Finset β) (k : ℕ) (hk : ∀ a ∈ S, (Fg a).card ≤ k) :
    (S.biUnion Fg : Set β).ncard ≤ k * S.card := by
  classical
  calc (S.biUnion Fg : Set β).ncard = (S.biUnion Fg).card := Set.ncard_coe_finset _
    _ ≤ ∑ a ∈ S, (Fg a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, k := Finset.sum_le_sum hk
    _ = k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem ncard_pairPowerSet_inter_three_zero_le (h : IsBallTilingSet 3 0 T)
    {p q : ℤ × ℤ} (hp : p ∈ threeZeroPairs) (hq : q ∈ threeZeroPairs)
    (hne : p ≠ q) (hle : q.2 - p.1 ≤ p.2 - q.1) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤ threeZeroInterBound T p q := by
  classical
  have hG : Finite G := h.finite_group
  obtain ⟨hp1a, hp1b, hp2a, hp2b, hpdiff⟩ := mem_threeZeroPairs_iff.mp hp
  obtain ⟨hq1a, hq1b, hq2a, hq2b, hqdiff⟩ := mem_threeZeroPairs_iff.mp hq
  have hi₁ := threeZeroPairs_fst_mem hp; have hj₁ := threeZeroPairs_snd_mem hp
  have hi₂ := threeZeroPairs_fst_mem hq; have hj₂ := threeZeroPairs_snd_mem hq
  have hni₁ : -p.1 ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
  have hni₂ : -q.1 ∈ puncturedIcc 0 3 := by rw [mem_puncturedIcc]; omega
  have hne_or : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by by_contra h; exact hne (Prod.ext (by omega) (by omega))
  dsimp only [threeZeroInterBound]
  by_cases hm3 : q.2 - p.1 ≤ 3
  · have hmem : q.2 - p.1 ∈ Finset.Icc (-2 * (0 : ℤ)) ((3 : ℤ) + (0 : ℤ)) := by
      rw [Finset.mem_Icc]; omega
    have hpsi_m : psi T (q.2 - p.1) (-q.1) p.2 = 0 :=
      h.psi_eq_zero_of_mem_puncturedIcc (by rw [mem_puncturedIcc]; omega) hni₂ hj₁
    have hle_gen := h.ncard_pairPowerSet_inter_pairPowerSet_le (by decide : (0 : ℕ) ≤ 3)
      hi₁ hj₁ hi₂ hj₂ hne hle hmem
    have hne0 : q.2 - p.1 ≠ 0 := by omega
    have hnotm4 : ¬(4 ≤ q.2 - p.1) := by omega
    have hnotmeq : ¬(q.2 - p.1 = 4) := by omega
    simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero, hne0, ↓reduceIte] at hle_gen
    by_cases hl4 : 4 ≤ p.2 - q.1
    · have hlt3 : (3 : ℤ) < p.2 - q.1 := by omega
      simp only [hlt3, ↓reduceIte, hpsi_m, mul_zero, add_zero] at hle_gen
      simpa only [hl4, hm3, hnotm4, hnotmeq, and_self, false_and, ↓reduceIte, add_zero]
        using hle_gen
    · have hlt3 : ¬((3 : ℤ) < p.2 - q.1) := by omega
      have hpsi_l : psi T (p.2 - q.1) (-p.1) q.2 = 0 :=
        h.psi_eq_zero_of_mem_puncturedIcc (by rw [mem_puncturedIcc]; omega) hni₁ hj₂
      simp only [hlt3, ↓reduceIte, hpsi_l, hpsi_m, mul_zero, add_zero] at hle_gen
      simpa only [hl4, hnotm4, hnotmeq, false_and, ↓reduceIte, add_zero] using hle_gen
  · have hm4 : q.2 - p.1 = 4 := by omega
    have hl4ge : 4 ≤ p.2 - q.1 := by omega
    have hm4ge : 4 ≤ q.2 - p.1 := by omega
    simp only [hl4ge, hm4ge, hm3, and_false, ↓reduceIte]
    have hsplit : pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2 ⊆
        {x : G | ∃ g ∈ T, g ^ (p.2 - q.1) ∈ pairPowerSet T (-p.1) q.2 ∧
          ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ g ^ (p.2 - q.1) = a ^ (-p.1) * b ^ q.2 ∧
            x = a ^ p.1 * g ^ p.2} ∪
        ({x : G | ∃ g ∈ T, g ^ (q.2 - p.1) ∈ pairPowerSet T (-q.1) p.2 ∧
          ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ g ^ (q.2 - p.1) = a ^ (-q.1) * b ^ p.2 ∧
            x = a ^ q.1 * g ^ q.2} ∪
         {x : G | ∃ g₁ ∈ T, ∃ g₂ ∈ T, g₁ ≠ g₂ ∧ g₂ ^ (p.2 - q.1) = g₁ ^ (q.2 - p.1) ∧
          x = g₁ ^ p.1 * g₂ ^ p.2}) := by
      rintro _ ⟨⟨g₁, hg₁, g₂, hg₂, hg12, rfl⟩, ⟨g₃, hg₃, g₄, hg₄, hg34, heq⟩⟩
      have heq' : g₃ ^ (-q.1) * g₂ ^ p.2 = g₁ ^ (-p.1) * g₄ ^ q.2 := by
        calc g₃ ^ (-q.1) * g₂ ^ p.2
            = (g₃ ^ q.1)⁻¹ * ((g₁ ^ p.1)⁻¹ * (g₁ ^ p.1 * g₂ ^ p.2)) := by
              rw [inv_mul_cancel_left, zpow_neg]
          _ = g₁ ^ (-p.1) * g₄ ^ q.2 := by
              rw [← heq, mul_left_comm (g₁ ^ p.1)⁻¹, inv_mul_cancel_left, zpow_neg]
      by_cases hg32 : g₃ = g₂
      · by_cases hg14 : g₁ = g₄
        · right; right; subst hg32; subst hg14; refine ⟨g₁, hg₁, g₃, hg₃, hg12, ?_, rfl⟩
          calc g₃ ^ (p.2 - q.1) = g₁ ^ (-p.1) * g₁ ^ q.2 := by
                rw [zpow_sub, ← zpow_neg, mul_comm, heq']
            _ = g₁ ^ (q.2 - p.1) := by rw [zpow_sub, ← zpow_neg, mul_comm]
        · left; subst hg32
          have hmul : g₃ ^ (p.2 - q.1) = g₁ ^ (-p.1) * g₄ ^ q.2 := by
            rw [zpow_sub, ← zpow_neg, mul_comm]; exact heq'
          exact ⟨g₃, hg₃, ⟨g₁, hg₁, g₄, hg₄, hg14, hmul.symm⟩, g₁, hg₁, g₄, hg₄, hg14, hmul, rfl⟩
      · by_cases hg14 : g₁ = g₄
        · right; left; subst hg14
          have hmul : g₁ ^ (q.2 - p.1) = g₃ ^ (-q.1) * g₂ ^ p.2 := by
            rw [zpow_sub, ← zpow_neg, mul_comm]; exact heq'.symm
          exact ⟨g₁, hg₁, ⟨g₃, hg₃, g₂, hg₂, hg32, hmul.symm⟩, g₃, hg₃, g₂, hg₂, hg32, hmul,
            heq.symm⟩
        · exfalso
          by_cases hset : ({-q.1, p.2} : Set ℤ) = {-p.1, q.2}
          · have hm1 : -q.1 ∈ ({-p.1, q.2} : Set ℤ) := hset ▸ by simp
            have hm2 : p.2 ∈ ({-p.1, q.2} : Set ℤ) := hset ▸ by simp
            have hm3' : -p.1 ∈ ({-q.1, p.2} : Set ℤ) := hset.symm ▸ by simp
            have hm4' : q.2 ∈ ({-q.1, p.2} : Set ℤ) := hset.symm ▸ by simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3' hm4'
            rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
            · rcases hm4' with h4 | h4 <;> exact hne (Prod.ext (by omega) (by omega))
            · exact hne (Prod.ext (by omega) (by omega))
            · by_cases hj12 : p.2 = q.2
              · exact hne (Prod.ext (by omega) hj12)
              · rw [h1, ← h2, mul_comm] at heq'
                obtain ⟨rfl, _⟩ := h.pairPowerSet_inj_of_ne hj₁ hj₂ hj12 hg₂ hg₃ hg₁ hg₄
                  (Ne.symm hg32) hg14 heq'
                exact hg12 rfl
            · rcases hm3' with h3 | h3 <;> exact hne (Prod.ext (by omega) (by omega))
          · exact Set.disjoint_left.mp (pairPowerSet_unordered_disjoint h hni₂ hj₁ hni₁ hj₂ hset)
              ⟨g₃, hg₃, g₂, hg₂, hg32, rfl⟩ ⟨g₁, hg₁, g₄, hg₄, hg14, heq'.symm⟩
    set F : Finset G := h.finite_set.toFinset
    have hFcard : F.card = T.ncard := by rw [← Set.ncard_coe_finset]; simp [F]
    have memT : ∀ {x}, x ∈ F → x ∈ T := (Set.Finite.mem_toFinset h.finite_set).mp
    have toF : ∀ {x}, x ∈ T → x ∈ F := (Set.Finite.mem_toFinset h.finite_set).mpr
    have hF_iff : ∀ {x}, x ∈ F ↔ x ∈ T := fun {_} ↦ Set.Finite.mem_toFinset h.finite_set
    have bound_shift : ∀ (a₁ b₁ m' u v : ℤ), u ∈ puncturedIcc 0 3 → v ∈ puncturedIcc 0 3 →
        {x : G | ∃ g ∈ T, g ^ m' ∈ pairPowerSet T u v ∧
          ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ g ^ m' = a ^ u * b ^ v ∧
            x = a ^ a₁ * g ^ b₁}.ncard ≤ (if u = v then 2 else 1) * psi T m' u v := by
      intro a₁ b₁ m' u v hu hv
      set W : Finset G := F.filter (fun g : G ↦ g ^ m' ∈ pairPowerSet T u v)
      let Fg : G → Finset G := fun g ↦
        ((F ×ˢ F).filter (fun r : G × G ↦ r.1 ≠ r.2 ∧ g ^ m' = r.1 ^ u * r.2 ^ v)).image
          (fun r ↦ r.1 ^ a₁ * g ^ b₁)
      have hsubW : {x : G | ∃ g ∈ T, g ^ m' ∈ pairPowerSet T u v ∧
          ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ g ^ m' = a ^ u * b ^ v ∧ x = a ^ a₁ * g ^ b₁} ⊆
          (W.biUnion Fg : Set G) := by
        rintro x ⟨g, hg, hgm, a, ha, b, hb, hab, hmul, rfl⟩
        simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
        exact ⟨g, Finset.mem_filter.mpr ⟨toF hg, hgm⟩, Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨toF ha, toF hb⟩, hab, hmul⟩, rfl⟩⟩
      have hFg_le : ∀ g ∈ W, (Fg g).card ≤ if u = v then 2 else 1 := by
        intro g hgW; obtain ⟨_, a, ha, b, hb, hab, hmul⟩ := Finset.mem_filter.mp hgW
        dsimp only [Fg]; split_ifs with huv
        · have hpair_sub :
              (F ×ˢ F).filter (fun r : G × G ↦ r.1 ≠ r.2 ∧ g ^ m' = r.1 ^ u * r.2 ^ v) ⊆
                {(a, b), (b, a)} := by
            intro ⟨c, d⟩ hcd; obtain ⟨hcdF, hnecd, hmul'⟩ := Finset.mem_filter.mp hcd
            obtain ⟨hcF, hdF⟩ := Finset.mem_product.mp hcdF
            rcases eq_or_swap_of_pair_eq hnecd (h.pairPowerSet_inj_unordered hv (memT hcF)
              (memT hdF) ha hb hnecd hab (by simpa [huv] using hmul'.symm.trans hmul.symm)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact Finset.card_image_le.trans
            ((Finset.card_le_card hpair_sub).trans Finset.card_le_two)
        · have hpair_sub :
              (F ×ˢ F).filter (fun r : G × G ↦ r.1 ≠ r.2 ∧ g ^ m' = r.1 ^ u * r.2 ^ v) ⊆
                {(a, b)} := by
            intro ⟨c, d⟩ hcd; obtain ⟨hcdF, hnecd, hmul'⟩ := Finset.mem_filter.mp hcd
            obtain ⟨hcF, hdF⟩ := Finset.mem_product.mp hcdF
            obtain ⟨rfl, rfl⟩ := h.pairPowerSet_inj_of_ne hu hv huv (memT hcF) (memT hdF)
              ha hb hnecd hab (hmul'.symm.trans hmul.symm)
            simp
          exact Finset.card_image_le.trans
            ((Finset.card_le_card hpair_sub).trans (le_of_eq (Finset.card_singleton _)))
      have hW_card : W.card = psi T m' u v := by
        dsimp only [W]; rw [← Set.ncard_coe_finset, psi_def]; congr 1; ext x; simp [hF_iff]
      exact (Set.ncard_le_ncard hsubW (Finset.finite_toSet _)).trans
        ((ncard_finset_biUnion_le_mul W Fg _ hFg_le).trans (by rw [hW_card]))
    have hS2 := bound_shift p.1 p.2 (p.2 - q.1) (-p.1) q.2 hni₁ hj₂
    have hS3 := bound_shift q.1 q.2 (q.2 - p.1) (-q.1) p.2 hni₂ hj₁
    have hS4 : {x : G | ∃ g₁ ∈ T, ∃ g₂ ∈ T, g₁ ≠ g₂ ∧ g₂ ^ (p.2 - q.1) = g₁ ^ (q.2 - p.1) ∧
        x = g₁ ^ p.1 * g₂ ^ p.2}.ncard ≤
        (if q.2 - p.1 = 4 ∧ p.2 - q.1 = 4 then (maxFiberCard T 4 - 1) * T.ncard else 0) +
          (if q.2 - p.1 = 4 ∧ 5 ≤ p.2 - q.1 then T.ncard else 0) := by
      by_cases hl4 : p.2 - q.1 = 4
      · let Fg : G → Finset G := fun g₂ ↦
          ((F.erase g₂).filter (fun g₁ : G ↦ g₁ ^ (4 : ℤ) = g₂ ^ (4 : ℤ))).image
            (fun g₁ ↦ g₁ ^ p.1 * g₂ ^ p.2)
        have hsub4 : {x : G | ∃ g₁ ∈ T, ∃ g₂ ∈ T, g₁ ≠ g₂ ∧ g₂ ^ (p.2 - q.1) = g₁ ^ (q.2 - p.1) ∧
            x = g₁ ^ p.1 * g₂ ^ p.2} ⊆ (F.biUnion Fg : Set G) := by
          rintro x ⟨g₁, hg₁, g₂, hg₂, hne12, hpow, rfl⟩; rw [hl4, hm4] at hpow
          simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
          exact ⟨g₂, toF hg₂, Finset.mem_image.mpr ⟨g₁, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hne12, toF hg₁⟩, hpow.symm⟩, rfl⟩⟩
        have hFg_le : ∀ g₂ ∈ F, (Fg g₂).card ≤ maxFiberCard T 4 - 1 := by
          intro g₂ hg₂; dsimp only [Fg]; refine Finset.card_image_le.trans ?_
          set S₁ := (F.erase g₂).filter (fun g₁ : G ↦ g₁ ^ (4 : ℤ) = g₂ ^ (4 : ℤ))
          have hins : insert g₂ S₁ ⊆ F.filter (fun g₁ : G ↦ g₁ ^ (4 : ℤ) = g₂ ^ (4 : ℤ)) := by
            intro x hx
            simp only [S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase] at hx ⊢
            rcases hx with rfl | ⟨⟨_, hxF⟩, hxeq⟩ <;> [exact ⟨hg₂, rfl⟩; exact ⟨hxF, hxeq⟩]
          have hle_max : (F.filter (fun g₁ : G ↦ g₁ ^ (4 : ℤ) = g₂ ^ (4 : ℤ))).card ≤
              maxFiberCard T 4 := by
            rw [← Set.ncard_coe_finset]
            have heqset :
                ((F.filter (fun g₁ : G ↦ g₁ ^ (4 : ℤ) = g₂ ^ (4 : ℤ)) : Finset G) : Set G) =
                  {x ∈ T | g₂ ^ (4 : ℤ) = x ^ (4 : ℤ)} := by ext x; simp [hF_iff, eq_comm]
            rw [heqset]; exact fiber_ncard_le_maxFiberCard h.finite_set 4 (memT hg₂)
          have hci : (insert g₂ S₁).card = S₁.card + 1 :=
            Finset.card_insert_of_notMem (by simp [S₁])
          have hcard_le := Finset.card_le_card hins; omega
        have hbound := (Set.ncard_le_ncard hsub4 (Finset.finite_toSet _)).trans
          (ncard_finset_biUnion_le_mul F Fg _ hFg_le)
        rw [hFcard, hm4, hl4] at hbound; simp only [hm4, hl4, and_self, ↓reduceIte]; omega
      · have h5 : 5 ≤ p.2 - q.1 := by omega
        have hinj_l : Set.InjOn (fun g₂ : G ↦ g₂ ^ (p.2 - q.1)) T := by
          rcases (by omega : p.2 - q.1 = 5 ∨ p.2 - q.1 = 6) with hl5 | hl6
          · intro x _ y _ hxy; rw [hl5] at hxy
            exact eq_of_zpow_eq_of_coprime (by simpa using coprime_five_card_of_three_zero h) hxy
          · intro x hx y hy hxy; rw [hl6] at hxy
            have h3 : (x ^ (2 : ℤ)) ^ (3 : ℤ) = (y ^ (2 : ℤ)) ^ (3 : ℤ) := by
              rw [← zpow_mul, ← zpow_mul]; simpa using hxy
            exact h.injOn_zpow (by rw [mem_puncturedIcc]; omega) hx hy
              (eq_of_zpow_eq_of_coprime (by simpa using coprime_three_card_of_three_zero h) h3)
        let Fg : G → Finset G := fun g₁ ↦
          (F.filter (fun g₂ : G ↦ g₂ ^ (p.2 - q.1) = g₁ ^ (q.2 - p.1))).image
            (fun g₂ ↦ g₁ ^ p.1 * g₂ ^ p.2)
        have hsub4 : {x : G | ∃ g₁ ∈ T, ∃ g₂ ∈ T, g₁ ≠ g₂ ∧ g₂ ^ (p.2 - q.1) = g₁ ^ (q.2 - p.1) ∧
            x = g₁ ^ p.1 * g₂ ^ p.2} ⊆ (F.biUnion Fg : Set G) := by
          rintro x ⟨g₁, hg₁, g₂, hg₂, _, hpow, rfl⟩
          simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
          exact ⟨g₁, toF hg₁, Finset.mem_image.mpr ⟨g₂, Finset.mem_filter.mpr ⟨toF hg₂, hpow⟩, rfl⟩⟩
        have hFg_le : ∀ g₁ ∈ F, (Fg g₁).card ≤ 1 := fun g₁ _ ↦
          Finset.card_image_le.trans (Finset.card_le_one.mpr fun a ha b hb ↦
            hinj_l (memT (Finset.mem_filter.mp ha).1) (memT (Finset.mem_filter.mp hb).1)
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
        have hbound := (Set.ncard_le_ncard hsub4 (Finset.finite_toSet _)).trans
          (ncard_finset_biUnion_le_mul F Fg 1 hFg_le)
        rw [hFcard, one_mul, hm4] at hbound
        simpa only [hm4, hl4, h5, and_self, and_false, ↓reduceIte, zero_add] using hbound
    have hunion_le := (Set.ncard_le_ncard hsplit (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
    omega

private def threeZeroList : List (ℤ × ℤ) :=
  [(-3, 2), (-2, 3), (-3, 1), (-2, 2), (-1, 3), (-2, 1), (-1, 2), (-1, 1)]

private theorem threeZeroList_nodup : threeZeroList.Nodup := by decide
private theorem threeZeroList_toFinset : threeZeroList.toFinset = threeZeroPairs := by decide

private def orientPair (pq : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if pq.2.2 - pq.1.1 ≤ pq.1.2 - pq.2.1 then pq else (pq.2, pq.1)

private def threeZeroOrientedList : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (pairsList threeZeroList).map orientPair

private theorem threeZeroOrientedList_mem_spec :
    ∀ pq ∈ threeZeroOrientedList,
      pq.1 ∈ threeZeroPairs ∧ pq.2 ∈ threeZeroPairs ∧ pq.1 ≠ pq.2 ∧
        pq.2.2 - pq.1.1 ≤ pq.1.2 - pq.2.1 := by decide

private def threeZeroDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, a :: as => c * a + threeZeroDot cs as

private theorem threeZeroDot_zipWith_add (xs ys zs : List ℕ)
    (h1 : xs.length = zs.length) (h2 : ys.length = zs.length) :
    threeZeroDot (List.zipWith (· + ·) xs ys) zs = threeZeroDot xs zs + threeZeroDot ys zs := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp [threeZeroDot] at h1 h2 ⊢
  | cons x xs ih =>
    cases ys with
    | nil => cases zs <;> simp at h1 h2
    | cons y ys =>
      cases zs with
      | nil => simp at h1
      | cons z zs =>
        simp only [List.zipWith_cons_cons, threeZeroDot, Nat.add_mul]
        have := ih ys zs (Nat.succ.inj h1) (Nat.succ.inj h2); omega

private theorem threeZeroDot_replicate_zero :
    ∀ (k : ℕ) (xs : List ℕ), threeZeroDot (List.replicate k 0) xs = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => by simp [List.replicate_succ, threeZeroDot, threeZeroDot_replicate_zero k xs]

private def psiTermCoeffs (k u v mult : ℕ) : List ℕ :=
  let c (k₀ u₀ v₀ : ℕ) : ℕ :=
    if k == k₀ && ((u == u₀ && v == v₀) || (u == v₀ && v == u₀)) then mult else 0
  [c 4 1 1, c 4 1 2, c 4 1 3, c 4 2 2, c 4 2 3, c 4 3 3,
   c 5 1 1, c 5 1 2, c 5 1 3, c 5 2 2, c 5 2 3,
   c 6 1 1, c 6 1 2, c 6 2 2, 0, 0, 0, 0, 0, 0, 0, 0]

private def threeZeroCoeffsNat (l u₁ v₁ m u₂ v₂ : ℕ) : List ℕ :=
  let c1 := if 4 ≤ l then psiTermCoeffs l u₁ v₁ (if u₁ == v₁ then 2 else 1)
    else List.replicate 22 0
  let c2 := if 4 ≤ m then psiTermCoeffs m u₂ v₂ (if u₂ == v₂ then 2 else 1)
    else List.replicate 22 0
  let cp (l₀ m₀ : ℕ) : ℕ := if l == l₀ && m == m₀ then 1 else 0
  let tail : List ℕ :=
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     cp 4 2, cp 4 3, cp 5 2, cp 5 3, cp 6 2, cp 6 3,
     if m == 4 && 5 ≤ l then 1 else 0,
     if m == 4 && l == 4 then 1 else 0]
  List.zipWith (· + ·) (List.zipWith (· + ·) c1 c2) tail

private def threeZeroCoeffs (p q : ℤ × ℤ) : List ℕ :=
  threeZeroCoeffsNat (p.2 - q.1).toNat (-p.1).toNat q.2.toNat
    (q.2 - p.1).toNat (-q.1).toNat p.2.toNat

private theorem threeZeroCoeffs_length (p q : ℤ × ℤ) : (threeZeroCoeffs p q).length = 22 := by
  dsimp only [threeZeroCoeffs, threeZeroCoeffsNat, psiTermCoeffs]
  by_cases h1 : 4 ≤ (p.2 - q.1).toNat <;> by_cases h2 : 4 ≤ (q.2 - p.1).toNat <;>
    simp only [h1, h2, ↓reduceIte] <;> rfl

private theorem sum_threeZeroCoeffs_eq :
    threeZeroOrientedList.foldl (fun acc pq ↦ List.zipWith (· + ·) acc (threeZeroCoeffs pq.1 pq.2))
      (List.replicate 22 0) =
      [6, 6, 2, 4, 4, 2, 4, 4, 2, 4, 0, 2, 2, 2, 3, 6, 2, 4, 1, 2, 5, 2] := by decide

private theorem psiTermCoeffs_dot (T : Set G) (p42 p43 p52 p53 p62 p63 n Cn : ℕ)
    (k u v mult : ℕ)
    (hk : k = 4 ∨ k = 5 ∨ k = 6) (hu1 : 1 ≤ u) (hu3 : u ≤ 3) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (hk5 : k = 5 → ¬(u = 3 ∧ v = 3)) (hk6 : k = 6 → u ≤ 2 ∧ v ≤ 2) :
    threeZeroDot (psiTermCoeffs k u v mult)
      [psi T 4 1 1, psi T 4 1 2, psi T 4 1 3, psi T 4 2 2, psi T 4 2 3, psi T 4 3 3,
       psi T 5 1 1, psi T 5 1 2, psi T 5 1 3, psi T 5 2 2, psi T 5 2 3,
       psi T 6 1 1, psi T 6 1 2, psi T 6 2 2, p42, p43, p52, p53, p62, p63, n, Cn] =
      mult * psi T (k : ℤ) (u : ℤ) (v : ℤ) := by
  rcases hk with rfl | rfl | rfl <;> interval_cases u <;> interval_cases v <;>
    simp_all [threeZeroDot, psiTermCoeffs, psi_comm]

private theorem sum_threeZeroInterBound_eq (T : Set G) (n C : ℕ)
    (hn : n = T.ncard) (hC : C = maxFiberCard T 4) :
    (threeZeroOrientedList.map fun pq ↦ threeZeroInterBound T pq.1 pq.2).sum =
      threeZeroDot [6, 6, 2, 4, 4, 2, 4, 4, 2, 4, 0, 2, 2, 2, 3, 6, 2, 4, 1, 2, 5, 2]
        [psi T 4 1 1, psi T 4 1 2, psi T 4 1 3, psi T 4 2 2, psi T 4 2 3, psi T 4 3 3,
         psi T 5 1 1, psi T 5 1 2, psi T 5 1 3, psi T 5 2 2, psi T 5 2 3,
         psi T 6 1 1, psi T 6 1 2, psi T 6 2 2,
         psiPow T 4 2, psiPow T 4 3, psiPow T 5 2, psiPow T 5 3, psiPow T 6 2, psiPow T 6 3,
         n, (C - 1) * n] := by
  generalize hatoms :
    ([psi T 4 1 1, psi T 4 1 2, psi T 4 1 3, psi T 4 2 2, psi T 4 2 3, psi T 4 3 3,
      psi T 5 1 1, psi T 5 1 2, psi T 5 1 3, psi T 5 2 2, psi T 5 2 3,
      psi T 6 1 1, psi T 6 1 2, psi T 6 2 2,
      psiPow T 4 2, psiPow T 4 3, psiPow T 5 2, psiPow T 5 3, psiPow T 6 2, psiPow T 6 3,
      n, (C - 1) * n] : List ℕ) = atoms
  have hatoms_len : atoms.length = 22 := by rw [← hatoms]; rfl
  have hzero22 : threeZeroDot (List.replicate 22 0) atoms = 0 :=
    threeZeroDot_replicate_zero 22 atoms
  have hterm_side : ∀ (l u v : ℤ),
      (4 ≤ l → (l = 4 ∨ l = 5 ∨ l = 6) ∧ 1 ≤ u ∧ u ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3 ∧
        (l = 5 → ¬(u = 3 ∧ v = 3)) ∧ (l = 6 → u ≤ 2 ∧ v ≤ 2)) →
      threeZeroDot (if 4 ≤ l.toNat then
          psiTermCoeffs l.toNat u.toNat v.toNat (if u.toNat == v.toNat then 2 else 1)
        else List.replicate 22 0) atoms =
        if 4 ≤ l then (if u = v then 2 else 1) * psi T l u v else 0 := by
    intro l u v hb
    by_cases hl : 4 ≤ l
    · have hl_nat : 4 ≤ l.toNat := by omega
      simp only [hl_nat, hl, ↓reduceIte]
      obtain ⟨hk, hu1, hu3, hv1, hv3, hk5, hk6⟩ := hb hl
      have hdot := hatoms ▸ psiTermCoeffs_dot T
        (psiPow T 4 2) (psiPow T 4 3) (psiPow T 5 2) (psiPow T 5 3)
        (psiPow T 6 2) (psiPow T 6 3) n ((C - 1) * n)
        l.toNat u.toNat v.toNat (if u.toNat == v.toNat then 2 else 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun h5 ⟨h1, h2⟩ ↦ hk5 (by omega) ⟨by omega, by omega⟩)
        (fun h6 ↦ ⟨by have := (hk6 (by omega)).1; omega, by have := (hk6 (by omega)).2; omega⟩)
      have hcast : psi T ↑l.toNat ↑u.toNat ↑v.toNat = psi T l u v := by congr 1 <;> omega
      have hmult : (if (u.toNat == v.toNat) = true then 2 else 1) = if u = v then 2 else 1 := by
        by_cases huv : u = v <;> simp [huv]; omega
      rw [hdot, hcast, hmult]
    · have hl_nat : ¬(4 ≤ l.toNat) := by omega
      simp only [hl_nat, hl, ↓reduceIte, hzero22]
  have hdtail : ∀ (l m : ℤ), 2 ≤ m → m ≤ l → l ≤ 6 →
      threeZeroDot [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        if l.toNat == 4 && m.toNat == 2 then 1 else 0,
        if l.toNat == 4 && m.toNat == 3 then 1 else 0,
        if l.toNat == 5 && m.toNat == 2 then 1 else 0,
        if l.toNat == 5 && m.toNat == 3 then 1 else 0,
        if l.toNat == 6 && m.toNat == 2 then 1 else 0,
        if l.toNat == 6 && m.toNat == 3 then 1 else 0,
        if m.toNat == 4 && 5 ≤ l.toNat then 1 else 0,
        if m.toNat == 4 && l.toNat == 4 then 1 else 0] atoms =
      (if 4 ≤ l ∧ m ≤ 3 then psiPow T l m else 0) +
      (if m = 4 ∧ l = 4 then (maxFiberCard T 4 - 1) * T.ncard else 0) +
      (if m = 4 ∧ 5 ≤ l then T.ncard else 0) := by
    intro l m hm2 hml hl6; have hm6 : m ≤ 6 := hml.trans hl6; rw [← hatoms]
    interval_cases m <;> interval_cases l <;> simp [threeZeroDot, hn, hC]
  have hterm_eq : ∀ pq ∈ threeZeroOrientedList,
      threeZeroInterBound T pq.1 pq.2 = threeZeroDot (threeZeroCoeffs pq.1 pq.2) atoms := by
    intro pq hpq
    obtain ⟨hp1, hp2, hne, hml⟩ := threeZeroOrientedList_mem_spec pq hpq
    obtain ⟨hp1a, hp1b, hp2a, hp2b, hpdiff⟩ := mem_threeZeroPairs_iff.mp hp1
    obtain ⟨hq1a, hq1b, hq2a, hq2b, hqdiff⟩ := mem_threeZeroPairs_iff.mp hp2
    have hne_or : pq.1.1 ≠ pq.2.1 ∨ pq.1.2 ≠ pq.2.2 := by
      by_contra h; exact hne (Prod.ext (by omega) (by omega))
    have hb1 : 4 ≤ pq.1.2 - pq.2.1 →
        (pq.1.2 - pq.2.1 = 4 ∨ pq.1.2 - pq.2.1 = 5 ∨ pq.1.2 - pq.2.1 = 6) ∧
        1 ≤ -pq.1.1 ∧ -pq.1.1 ≤ 3 ∧ 1 ≤ pq.2.2 ∧ pq.2.2 ≤ 3 ∧
        (pq.1.2 - pq.2.1 = 5 → ¬(-pq.1.1 = 3 ∧ pq.2.2 = 3)) ∧
        (pq.1.2 - pq.2.1 = 6 → -pq.1.1 ≤ 2 ∧ pq.2.2 ≤ 2) := fun _ ↦ by omega
    have hb2 : 4 ≤ pq.2.2 - pq.1.1 →
        (pq.2.2 - pq.1.1 = 4 ∨ pq.2.2 - pq.1.1 = 5 ∨ pq.2.2 - pq.1.1 = 6) ∧
        1 ≤ -pq.2.1 ∧ -pq.2.1 ≤ 3 ∧ 1 ≤ pq.1.2 ∧ pq.1.2 ≤ 3 ∧
        (pq.2.2 - pq.1.1 = 5 → ¬(-pq.2.1 = 3 ∧ pq.1.2 = 3)) ∧
        (pq.2.2 - pq.1.1 = 6 → -pq.2.1 ≤ 2 ∧ pq.1.2 ≤ 2) := fun _ ↦ by omega
    dsimp only [threeZeroInterBound, threeZeroCoeffs, threeZeroCoeffsNat]
    set c1 := if 4 ≤ (pq.1.2 - pq.2.1).toNat then
      psiTermCoeffs (pq.1.2 - pq.2.1).toNat (-pq.1.1).toNat pq.2.2.toNat
        (if (-pq.1.1).toNat == pq.2.2.toNat then 2 else 1) else List.replicate 22 0
    set c2 := if 4 ≤ (pq.2.2 - pq.1.1).toNat then
      psiTermCoeffs (pq.2.2 - pq.1.1).toNat (-pq.2.1).toNat pq.1.2.toNat
        (if (-pq.2.1).toNat == pq.1.2.toNat then 2 else 1) else List.replicate 22 0
    have hlen1 : c1.length = 22 := by dsimp only [c1]; split_ifs <;> rfl
    have hlen2 : c2.length = 22 := by dsimp only [c2]; split_ifs <;> rfl
    have hlen12 : (List.zipWith (· + ·) c1 c2).length = atoms.length := by
      rw [List.length_zipWith, hlen1, hlen2, hatoms_len]; rfl
    have htail_len : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        if (pq.1.2 - pq.2.1).toNat == 4 && (pq.2.2 - pq.1.1).toNat == 2 then 1 else 0,
        if (pq.1.2 - pq.2.1).toNat == 4 && (pq.2.2 - pq.1.1).toNat == 3 then 1 else 0,
        if (pq.1.2 - pq.2.1).toNat == 5 && (pq.2.2 - pq.1.1).toNat == 2 then 1 else 0,
        if (pq.1.2 - pq.2.1).toNat == 5 && (pq.2.2 - pq.1.1).toNat == 3 then 1 else 0,
        if (pq.1.2 - pq.2.1).toNat == 6 && (pq.2.2 - pq.1.1).toNat == 2 then 1 else 0,
        if (pq.1.2 - pq.2.1).toNat == 6 && (pq.2.2 - pq.1.1).toNat == 3 then 1 else 0,
        if (pq.2.2 - pq.1.1).toNat == 4 && 5 ≤ (pq.1.2 - pq.2.1).toNat then 1 else 0,
        if (pq.2.2 - pq.1.1).toNat == 4 && (pq.1.2 - pq.2.1).toNat == 4 then 1 else 0].length =
        atoms.length := hatoms_len.symm
    rw [threeZeroDot_zipWith_add _ _ atoms hlen12 htail_len,
      threeZeroDot_zipWith_add _ _ atoms (hlen1.trans hatoms_len.symm)
        (hlen2.trans hatoms_len.symm),
      hterm_side _ _ _ hb1, hterm_side _ _ _ hb2,
      hdtail (pq.1.2 - pq.2.1) (pq.2.2 - pq.1.1) (by omega) hml (by omega)]
    omega
  have hfold : ∀ (l : List ((ℤ × ℤ) × (ℤ × ℤ))) (acc : List ℕ), acc.length = 22 →
      threeZeroDot (l.foldl (fun a pq ↦ List.zipWith (· + ·) a (threeZeroCoeffs pq.1 pq.2)) acc)
        atoms =
        threeZeroDot acc atoms +
          (l.map fun pq ↦ threeZeroDot (threeZeroCoeffs pq.1 pq.2) atoms).sum := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons pq l ih =>
      intro acc hacc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hlen' : (List.zipWith (· + ·) acc (threeZeroCoeffs pq.1 pq.2)).length = 22 := by
        rw [List.length_zipWith, hacc, threeZeroCoeffs_length]; rfl
      rw [ih _ hlen', threeZeroDot_zipWith_add _ _ atoms (hacc.trans hatoms_len.symm)
        ((threeZeroCoeffs_length pq.1 pq.2).trans hatoms_len.symm)]
      omega
  have hfold_list := congr_arg (fun c ↦ threeZeroDot c atoms) sum_threeZeroCoeffs_eq
  rw [List.map_congr_left hterm_eq]
  have hfold0 := hfold threeZeroOrientedList (List.replicate 22 0) rfl
  rw [hfold_list, hzero22, zero_add] at hfold0; exact hfold0.symm

private theorem seven_mul_ncard_le_forty_add_seven_mul (h : IsBallTilingSet 3 0 T) :
    7 * T.ncard ≤ 40 + 7 * maxFiberCard T 4 := by
  have hG : Finite G := h.finite_group
  set n := T.ncard; set C := maxFiberCard T 4
  rcases eq_or_ne n 0 with hn0 | hn0
  · omega
  have hC_pos : 1 ≤ C := by
    obtain ⟨g₀, hg₀⟩ := Set.nonempty_of_ncard_ne_zero hn0
    have h1 : 1 ≤ {x ∈ T | g₀ ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard := by
      rw [← Set.ncard_singleton g₀]
      exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ⟨hg₀, rfl⟩)
        (h.finite_set.subset fun _ hx ↦ hx.1)
    exact h1.trans (fiber_ncard_le_maxFiberCard h.finite_set 4 hg₀)
  have hunion_le : (⋃ p ∈ threeZeroPairs, pairPowerSet T p.1 p.2).ncard ≤ Nat.card G - 1 := by
    have hsub : (⋃ p ∈ threeZeroPairs, pairPowerSet T p.1 p.2) ⊆ (Set.univ : Set G) \ {1} := by
      rintro x hx; simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨p, hp, hxp⟩ := hx; refine ⟨Set.mem_univ x, ?_⟩; rintro rfl
      exact h.one_notMem_pairPowerSet_of_neg_mem (threeZeroPairs_fst_mem hp)
        (threeZeroPairs_snd_mem hp) hxp
    calc _ ≤ ((Set.univ : Set G) \ {1}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Nat.card G - 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ (1 : G))) (Set.toFinite _),
          Set.ncard_univ, Set.ncard_singleton]
  have hbonf := sum_ncard_le_ncard_biUnion_add_pairsList threeZeroList threeZeroList_nodup
    (fun p ↦ pairPowerSet T p.1 p.2)
  rw [threeZeroList_toFinset] at hbonf
  have hpairs_eq : ((pairsList threeZeroList).map fun pq ↦
      (pairPowerSet T pq.1.1 pq.1.2 ∩ pairPowerSet T pq.2.1 pq.2.2).ncard).sum =
      (threeZeroOrientedList.map fun pq ↦
        (pairPowerSet T pq.1.1 pq.1.2 ∩ pairPowerSet T pq.2.1 pq.2.2).ncard).sum := by
    simp only [threeZeroOrientedList, List.map_map]; congr 1
    refine List.map_congr_left fun pq _ ↦ ?_
    dsimp only [Function.comp_def, orientPair]; split_ifs
    exacts [rfl, congr_arg Set.ncard (Set.inter_comm _ _)]
  rw [hpairs_eq] at hbonf
  have hsingle_sum : 8 * (n ^ 2 - n) ≤
      (threeZeroList.map fun p ↦ (pairPowerSet T p.1 p.2).ncard).sum +
        3 * (((C - 1) * n) / 2) + (2 * psi T 4 1 3 + 2 * psi T 4 2 2 + 2 * psi T 5 2 3) := by
    have h_m2_1 := h.ncard_pairPowerSet_three_zero_of_sub_le_three
      (i := -2) (j := 1) (by decide) (by decide)
    have h_m1_1 := h.ncard_pairPowerSet_three_zero_of_sub_le_three
      (i := -1) (j := 1) (by decide) (by decide)
    have h_m1_2 := h.ncard_pairPowerSet_three_zero_of_sub_le_three
      (i := -1) (j := 2) (by decide) (by decide)
    have h_m3_1 := h.ncard_pairPowerSet_three_zero_of_sub_eq_four_ge
      (i := -3) (j := 1) (by decide) (by decide)
    have h_m2_2 := h.ncard_pairPowerSet_three_zero_of_sub_eq_four_ge
      (i := -2) (j := 2) (by decide) (by decide)
    have h_m1_3 := h.ncard_pairPowerSet_three_zero_of_sub_eq_four_ge
      (i := -1) (j := 3) (by decide) (by decide)
    have h_m3_2 := h.ncard_pairPowerSet_three_zero_of_sub_eq_five
      (i := -3) (j := 2) (by decide) (by decide)
    have h_m2_3 := h.ncard_pairPowerSet_three_zero_of_sub_eq_five
      (i := -2) (j := 3) (by decide) (by decide)
    have hif1 : (if (-(-3 : ℤ)) = (1 : ℤ) then (2 : ℕ) else 1) = 1 := by decide
    have hif2 : (if (-(-2 : ℤ)) = (2 : ℤ) then (2 : ℕ) else 1) = 2 := by decide
    have hif3 : (if (-(-1 : ℤ)) = (3 : ℤ) then (2 : ℕ) else 1) = 1 := by decide
    rw [hif1, psi_comm T 4 (-(-3)) 1] at h_m3_1
    rw [hif2] at h_m2_2; rw [hif3] at h_m1_3; rw [psi_comm T 5 (-(-3)) 2] at h_m3_2
    norm_num at h_m3_1 h_m2_2 h_m1_3 h_m3_2 h_m2_3
    simp only [threeZeroList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [n, C] at h_m2_1 h_m1_1 h_m1_2 h_m3_1 h_m2_2 h_m1_3 h_m3_2 h_m2_3 ⊢; omega
  have hinter_bound :
      (threeZeroOrientedList.map fun pq ↦
        (pairPowerSet T pq.1.1 pq.1.2 ∩ pairPowerSet T pq.2.1 pq.2.2).ncard).sum +
        (2 * psi T 4 1 3 + 2 * psi T 4 2 2 + 2 * psi T 5 2 3) ≤
      (6 * psi T 4 1 1 + 6 * psi T 4 1 2 + 4 * psi T 4 1 3 + 6 * psi T 4 2 2 +
        4 * psi T 4 2 3 + 2 * psi T 4 3 3 + 3 * psiPow T 4 2 + 6 * psiPow T 4 3) +
      (4 * psi T 5 1 1 + 4 * psi T 5 1 2 + 2 * psi T 5 1 3 + 4 * psi T 5 2 2 +
        2 * psi T 5 2 3 + 2 * psiPow T 5 2 + 4 * psiPow T 5 3) +
      (2 * psi T 6 1 1 + 2 * psi T 6 1 2 + 2 * psi T 6 2 2 + psiPow T 6 2 + 2 * psiPow T 6 3) +
      5 * n + 2 * ((C - 1) * n) := by
    have hsum_le : (threeZeroOrientedList.map fun pq ↦
        (pairPowerSet T pq.1.1 pq.1.2 ∩ pairPowerSet T pq.2.1 pq.2.2).ncard).sum ≤
        (threeZeroOrientedList.map fun pq ↦ threeZeroInterBound T pq.1 pq.2).sum :=
      List.sum_le_sum fun pq hpq ↦ by
        obtain ⟨h1, h2, hne, hle⟩ := threeZeroOrientedList_mem_spec pq hpq
        exact ncard_pairPowerSet_inter_three_zero_le h h1 h2 hne hle
    rw [sum_threeZeroInterBound_eq T n C rfl rfl] at hsum_le
    simp only [threeZeroDot, zero_mul, zero_add, add_zero] at hsum_le; omega
  have hpsi_sum : ∀ m : ℤ,
      (psiPow T m 1 + psiPow T m 2 + psiPow T m 3) +
        (psi T m 1 1 + psi T m 1 2 + psi T m 1 3 + psi T m 2 2 + psi T m 2 3 + psi T m 3 3) ≤
        n := by
    intro m; have hs := h.psi_sum_eq m
    simp only [Nat.cast_zero, neg_zero, Nat.cast_ofNat] at hs
    rw [show puncturedIcc (0 : ℤ) 3 = {1, 2, 3} by decide] at hs
    simp only [Finset.filter_insert, Finset.filter_singleton] at hs
    norm_num at hs; dsimp only [n]; omega
  have hpsi4_le := hpsi_sum 4; have hpsi5_le := hpsi_sum 5; have hpsi6_le := hpsi_sum 6
  have h2G : 2 * Nat.card G = 2 + 6 * n + 9 * (n * (n - 1)) := two_mul_card_three_zero h
  have hG_pos : 1 ≤ Nat.card G := Nat.card_pos
  have hsq_sub : n ^ 2 - n = n * (n - 1) := by cases n <;> simp [sq, Nat.mul_succ]
  rw [hsq_sub] at hsingle_sum
  set X := n * (n - 1); set Y := (C - 1) * n
  have hhalf : 2 * (Y / 2) ≤ Y := Nat.mul_div_le Y 2
  have hquad : 7 * X ≤ 40 * n + 7 * Y := by omega
  have hCn : Y + n = C * n := by
    dsimp only [Y]; rw [Nat.sub_mul, one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hC_pos)
  have hquad' : (7 * n) * n ≤ (40 + 7 * C) * n := by
    calc (7 * n) * n = 7 * (X + n) := by
          dsimp only [X]; cases n with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
      _ = 7 * X + 7 * n := by ring
      _ ≤ (40 * n + 7 * Y) + 7 * n := Nat.add_le_add_right hquad _
      _ = 40 * n + 7 * (Y + n) := by ring
      _ = 40 * n + 7 * (C * n) := by rw [hCn]
      _ = (40 + 7 * C) * n := by ring
  exact Nat.le_of_mul_le_mul_right hquad' (Nat.pos_of_ne_zero hn0)

private theorem maxFiberCard_four_le_three_of_two_torsion_le_seven (h : IsBallTilingSet 3 0 T)
    (hH7 : {a : G | a ^ (2 : ℤ) = 1}.ncard ≤ 7) : maxFiberCard T 4 ≤ 3 := by
  classical
  have hG : Finite G := h.finite_group
  have h2I : (2 : ℤ) ∈ puncturedIcc (-(0 : ℕ)) (3 : ℕ) := by rw [mem_puncturedIcc]; omega
  let H : Set G := {a : G | a ^ (2 : ℤ) = 1}
  have hH7' : H.ncard ≤ 7 := hH7
  refine maxFiberCard_le_of_forall_mem 4 fun g hg ↦ ?_
  by_contra hgt
  set F : Finset G :=
    (h.finite_set.subset (fun x (hx : x ∈ {x ∈ T | g ^ (4 : ℤ) = x ^ (4 : ℤ)}) ↦ hx.1)).toFinset
  have hFcard : 4 ≤ F.card := by
    have : F.card = {x ∈ T | g ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard := by
      rw [← Set.ncard_coe_finset]; simp [F]
    omega
  have memF : ∀ {x}, x ∈ F → x ∈ T ∧ x ^ (4 : ℤ) = g ^ (4 : ℤ) := fun hx ↦
    let hx' := (Set.Finite.mem_toFinset _).mp hx; ⟨hx'.1, hx'.2.symm⟩
  obtain ⟨x₀, hx₀F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨x₁, hx₁E⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₀F]; omega)
  obtain ⟨hx₁₀, hx₁F⟩ := Finset.mem_erase.mp hx₁E
  obtain ⟨x₂, hx₂E⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hx₁E, Finset.card_erase_of_mem hx₀F]; omega)
  obtain ⟨hx₂₁, hx₂E'⟩ := Finset.mem_erase.mp hx₂E
  obtain ⟨hx₂₀, hx₂F⟩ := Finset.mem_erase.mp hx₂E'
  obtain ⟨x₃, hx₃E⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx₂E, Finset.card_erase_of_mem hx₁E,
      Finset.card_erase_of_mem hx₀F]; omega)
  obtain ⟨hx₃₂, hx₃E'⟩ := Finset.mem_erase.mp hx₃E
  obtain ⟨hx₃₁, hx₃E''⟩ := Finset.mem_erase.mp hx₃E'
  obtain ⟨hx₃₀, hx₃F⟩ := Finset.mem_erase.mp hx₃E''
  have hx₁₂ : x₁ ≠ x₂ := hx₂₁.symm; have hx₀₃ : x₀ ≠ x₃ := hx₃₀.symm
  have hx₁₃ : x₁ ≠ x₃ := hx₃₁.symm; have hx₂₃ : x₂ ≠ x₃ := hx₃₂.symm
  obtain ⟨hx₀T, hx₀4⟩ := memF hx₀F; obtain ⟨hx₁T, hx₁4⟩ := memF hx₁F
  obtain ⟨hx₂T, hx₂4⟩ := memF hx₂F; obtain ⟨hx₃T, hx₃4⟩ := memF hx₃F
  let a₁ := (x₁ * x₀⁻¹) ^ (2 : ℤ); let a₂ := (x₂ * x₀⁻¹) ^ (2 : ℤ)
  let a₃ := (x₃ * x₀⁻¹) ^ (2 : ℤ)
  have hu4 : ∀ x : G, x ^ (4 : ℤ) = g ^ (4 : ℤ) → ((x * x₀⁻¹) ^ (2 : ℤ)) ^ (2 : ℤ) = 1 := by
    intro x hx4; rw [← zpow_mul]; change (x * x₀⁻¹) ^ (4 : ℤ) = 1
    rw [mul_zpow, inv_zpow, hx4, hx₀4, mul_inv_cancel]
  have ha₁H : a₁ ∈ H := hu4 x₁ hx₁4
  have ha₂H : a₂ ∈ H := hu4 x₂ hx₂4
  have ha₃H : a₃ ∈ H := hu4 x₃ hx₃4
  have ha_ne1 : ∀ {x : G}, x ∈ T → x ≠ x₀ → (x * x₀⁻¹) ^ (2 : ℤ) ≠ 1 := fun hxT hne hsq ↦ by
    rw [mul_zpow, inv_zpow, mul_inv_eq_one] at hsq; exact hne (h.injOn_zpow h2I hxT hx₀T hsq)
  have ha_ne : ∀ {x y : G}, x ∈ T → y ∈ T → x ≠ y →
      (x * x₀⁻¹) ^ (2 : ℤ) ≠ (y * x₀⁻¹) ^ (2 : ℤ) := fun hxT hyT hne hsq ↦ by
    rw [mul_zpow, mul_zpow] at hsq; exact hne (h.injOn_zpow h2I hxT hyT (mul_right_cancel hsq))
  have ha1_ne1 : a₁ ≠ 1 := ha_ne1 hx₁T hx₁₀; have ha2_ne1 : a₂ ≠ 1 := ha_ne1 hx₂T hx₂₀
  have ha3_ne1 : a₃ ≠ 1 := ha_ne1 hx₃T hx₃₀; have ha12 : a₁ ≠ a₂ := ha_ne hx₁T hx₂T hx₁₂
  have ha13 : a₁ ≠ a₃ := ha_ne hx₁T hx₃T hx₁₃; have ha23 : a₂ ≠ a₃ := ha_ne hx₂T hx₃T hx₂₃
  have hsq1 : a₁ * a₁ = 1 := by rw [← zpow_two]; exact ha₁H
  have hsq2 : a₂ * a₂ = 1 := by rw [← zpow_two]; exact ha₂H
  have hsq1' : ∀ x : G, a₁ * (a₁ * x) = x := fun x ↦ by rw [← mul_assoc, hsq1, one_mul]
  let V4 : Finset G := {1, a₁, a₂, a₁ * a₂}
  have hV4_card : V4.card = 4 := by
    have ha12_ne1 : a₁ * a₂ ≠ 1 := fun h1 ↦ ha12 (mul_right_cancel (b := a₂) (by rw [h1, hsq2]))
    have ha12_nea1 : a₁ * a₂ ≠ a₁ := fun h1 ↦
      ha2_ne1 (mul_left_cancel (a := a₁) (by simpa using h1))
    have ha12_nea2 : a₁ * a₂ ≠ a₂ := fun h1 ↦
      ha1_ne1 (mul_right_cancel (b := a₂) (by simpa using h1))
    exact Finset.card_eq_four.mpr ⟨1, a₁, a₂, a₁ * a₂, ha1_ne1.symm, ha2_ne1.symm, ha12_ne1.symm,
      ha12, ha12_nea1.symm, ha12_nea2.symm, rfl⟩
  have hV4_H : ∀ p ∈ V4, p ∈ H := by
    intro p hp; simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [one_zpow 2, ha₁H, ha₂H,
      by change (a₁ * a₂) ^ (2 : ℤ) = 1; rw [mul_zpow, ha₁H, ha₂H, one_mul]]
  have hV4_sq : ∀ p ∈ V4, p * p = 1 := fun p hp ↦ by rw [← zpow_two]; exact hV4_H p hp
  have hV4_mul : ∀ p ∈ V4, ∀ q ∈ V4, q * p ∈ V4 := by
    intro p hp q hq; simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hp hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;>
      simp [mul_assoc, hsq1, hsq2, hsq1', mul_left_comm a₂ a₁, mul_comm a₂ a₁]
  have hH_sub_V4 : ∀ z : G, z ^ (2 : ℤ) = 1 → z ∈ V4 := by
    intro z hz2; by_contra hzV
    let S8 : Finset G := V4 ∪ V4.image (fun p ↦ z * p)
    have hS8_sub : (S8 : Set G) ⊆ H := by
      intro w hw; simp only [S8, Finset.coe_union, Finset.coe_image, Set.mem_union,
        Set.mem_image] at hw
      rcases hw with hwV | ⟨p, hpV, rfl⟩
      exacts [hV4_H w hwV,
        by change (z * p) ^ (2 : ℤ) = 1; rw [mul_zpow, hz2, hV4_H p hpV, one_mul]]
    have hdisj : Disjoint V4 (V4.image fun p ↦ z * p) :=
      Finset.disjoint_left.mpr fun q hqV hqI ↦ by
        obtain ⟨p, hpV, rfl⟩ := Finset.mem_image.mp hqI
        exact hzV ((by rw [mul_assoc, hV4_sq p hpV, mul_one] : z = (z * p) * p) ▸
          hV4_mul p hpV (z * p) hqV)
    have hcard8 : S8.card = 8 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (mul_right_injective z), hV4_card]
    have h8le : 8 ≤ H.ncard := by
      rw [← hcard8, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hS8_sub (Set.toFinite _)
    omega
  have ha12_eq : a₁ * a₂ = a₃ := by
    have ha3V := hH_sub_V4 a₃ ha₃H
    simp only [V4, Finset.mem_insert, Finset.mem_singleton] at ha3V
    rcases ha3V with h | h | h | h
    exacts [absurd h ha3_ne1, absurd h ha13.symm, absurd h ha23.symm, h.symm]
  have hprod2 : x₁ ^ (2 : ℤ) * x₂ ^ (2 : ℤ) = x₀ ^ (2 : ℤ) * x₃ ^ (2 : ℤ) := by
    calc x₁ ^ (2 : ℤ) * x₂ ^ (2 : ℤ)
        = (x₁ ^ (2 : ℤ) * (x₀ ^ (2 : ℤ))⁻¹) * (x₂ ^ (2 : ℤ) * (x₀ ^ (2 : ℤ))⁻¹) *
            (x₀ ^ (2 : ℤ) * x₀ ^ (2 : ℤ)) := by
          calc x₁ ^ (2 : ℤ) * x₂ ^ (2 : ℤ)
              = (x₁ ^ (2 : ℤ) * ((x₀ ^ (2 : ℤ))⁻¹ * x₀ ^ (2 : ℤ))) *
                  (x₂ ^ (2 : ℤ) * ((x₀ ^ (2 : ℤ))⁻¹ * x₀ ^ (2 : ℤ))) := by simp [inv_mul_cancel]
            _ = _ := by ac_rfl
      _ = a₁ * a₂ * (x₀ ^ (2 : ℤ) * x₀ ^ (2 : ℤ)) := by
          dsimp only [a₁, a₂]; rw [mul_zpow, mul_zpow, inv_zpow]
      _ = (x₃ ^ (2 : ℤ) * (x₀ ^ (2 : ℤ))⁻¹) * (x₀ ^ (2 : ℤ) * x₀ ^ (2 : ℤ)) := by
          rw [ha12_eq]; dsimp only [a₃]; rw [mul_zpow, inv_zpow]
      _ = x₀ ^ (2 : ℤ) * x₃ ^ (2 : ℤ) := by rw [mul_assoc, inv_mul_cancel_left, mul_comm]
  rcases eq_or_swap_of_pair_eq hx₁₂ (h.pairPowerSet_inj_unordered h2I hx₁T hx₂T hx₀T hx₃T
    hx₁₂ hx₀₃ hprod2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
  exacts [hx₁₀ rfl, hx₁₃ rfl]

/-- For `IsBallTilingSet 3 0 T`, `|T| ≤ 6`. -/
theorem ncard_le_six_of_three_zero (h : IsBallTilingSet 3 0 T) : T.ncard ≤ 6 := by
  have hG : Finite G := h.finite_group
  have hC4 := maxFiberCard_four_le_four h; have h7 := seven_mul_ncard_le_forty_add_seven_mul h
  by_contra hgt
  rcases (by omega : (T.ncard = 7 ∨ T.ncard = 8) ∨ T.ncard = 9) with hn78 | hn9
  · have hodd : Nat.card G % 2 = 1 := by
      have hc := h.card_group; rcases hn78 with hn | hn <;> rw [hn] at hc <;>
        norm_num [Nat.choose_two_right] at hc <;> omega
    have hcop4 : Nat.Coprime (4 : ℤ).natAbs (Nat.card G) := by
      simpa using Nat.Coprime.pow_left 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    have hC1 : maxFiberCard T 4 ≤ 1 := by
      rw [maxFiberCard_def]
      rcases Set.eq_empty_or_nonempty T with rfl | ⟨g₀, hg₀⟩
      · simp at hn78
      · refine csSup_le ⟨_, ⟨⟨g₀, hg₀⟩, rfl⟩⟩ ?_; rintro _ ⟨⟨g, _⟩, rfl⟩
        calc {x ∈ T | g ^ (4 : ℤ) = x ^ (4 : ℤ)}.ncard
            ≤ ({g} : Set G).ncard := Set.ncard_le_ncard
              (fun x hx ↦ Set.mem_singleton_iff.mpr (eq_of_zpow_eq_of_coprime hcop4 hx.2.symm))
              (Set.finite_singleton g)
          _ = 1 := Set.ncard_singleton g
    omega
  · have h352 : Nat.card G = 352 := by rw [h.card_group, hn9]; decide
    have hH7 : {a : G | a ^ (2 : ℤ) = 1}.ncard ≤ 7 := by
      have hmul := ncard_two_torsion_mul_le h
      have h46 : 1 + 9 + Nat.choose 9 2 = 46 := by decide
      rw [hn9, h352, h46] at hmul; omega
    have hC3 := maxFiberCard_four_le_three_of_two_torsion_le_seven h hH7
    omega

/-- For `IsBallTilingSet 3 0 T`, `7 * T.ncard ≤ 42 + 5 * maxFiberCard T 4`. -/
theorem seven_mul_ncard_le_three_zero (h : IsBallTilingSet 3 0 T) :
    7 * T.ncard ≤ 42 + 5 * maxFiberCard T 4 := by
  have h6 := h.ncard_le_six_of_three_zero
  omega

end ThreeZeroBounds

end IsBallTilingSet

end Papers.arxiv_2505_08495
