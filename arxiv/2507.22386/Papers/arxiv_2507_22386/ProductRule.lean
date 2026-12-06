module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Nat.Choose.Sum
public import Papers.arxiv_2507_22386.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Product Rule for Rectangular Rook Sums

This module formalizes Section 1.2 of Darij Grinberg, *Rook sums in the symmetric group algebra*
(`arXiv:2507.22386`), establishing the integer structure constant `ω_{B,C}` and the three forms of
the multiplication formula for rectangular rook sums `∇_{D,C} * ∇_{B,A}` in `k[S_n]`.

## Main declarations

* **Structure constants**: `omegaBC`, `omegaBC_def`, `omegaBC_pos`, `omegaBC_eq_sdiff_union`,
  `omegaBC_comm`.
* **Product fiber counting**: `productFibers`, `productFibers_def`, `mem_productFibers`,
  `card_perm_smul_eq`, `card_productFibers_eq_zero`, `card_productFibers_eq_omegaBC`.
* **Alternating binomial identities**: `sum_range_negOnePow_choose_mul_choose`,
  `sum_powerset_negOnePow_card_choose`.
* **Product rule for rectangular rook sums**: `nabla_mul_nabla_eq`,
  `nabla_mul_nabla_eq_sum_nabla`, `nabla_mul_nabla_eq_sum_tildeNabla`.

## Source correspondence

* `rooksn.tex`:
  - Definition `def.omegaBC` (`lines 597–606`): `omegaBC`, `omegaBC_pos`.
  - Lemma `lem.Nabla.prod0.a` (`lines 644–660`): `productFibers`,
    `card_productFibers_eq_zero`, `card_productFibers_eq_omegaBC`.
  - Lemma `lem.Nabla.prod0.bn` (`lines 808–818`):
    `sum_range_negOnePow_choose_mul_choose`.
  - Lemma `lem.Nabla.prod0.b` (`lines 907–919`):
    `sum_powerset_negOnePow_card_choose`.
  - Theorem `thm.Nabla.prod0` (`lines 608–638`):
    - part (a): `nabla_mul_nabla_eq`;
    - part (b): `nabla_mul_nabla_eq_sum_nabla`;
    - part (c): `nabla_mul_nabla_eq_sum_tildeNabla`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators MonoidAlgebra

section OmegaBC

/-- The positive integer structure constant
`ω_{B,C} = |B ∩ C|! · |B \ C|! · |C \ B|! · |[n] \ (B ∪ C)|!`. -/
@[expose]
def omegaBC {n : ℕ} (B C : Finset (Fin n)) : ℕ :=
  Nat.factorial (B ∩ C).card * Nat.factorial (B \ C).card *
    Nat.factorial (C \ B).card * Nat.factorial (B ∪ C)ᶜ.card

theorem omegaBC_def {n : ℕ} (B C : Finset (Fin n)) :
    omegaBC B C =
      Nat.factorial (B ∩ C).card * Nat.factorial (B \ C).card *
        Nat.factorial (C \ B).card * Nat.factorial (B ∪ C)ᶜ.card :=
  rfl

/-- Explicit expression for `ω_{B,C}` using `Finset.univ \ (B ∪ C)`. -/
theorem omegaBC_eq_sdiff_union {n : ℕ} (B C : Finset (Fin n)) :
    omegaBC B C =
      Nat.factorial (B ∩ C).card * Nat.factorial (B \ C).card *
        Nat.factorial (C \ B).card * Nat.factorial (Finset.univ \ (B ∪ C)).card := by
  rw [omegaBC_def, Finset.compl_eq_univ_sdiff]

/-- `ω_{B,C}` is strictly positive. -/
theorem omegaBC_pos {n : ℕ} (B C : Finset (Fin n)) : 0 < omegaBC B C := by
  rw [omegaBC_def]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)) (Nat.factorial_pos _)

/-- `ω_{B,C}` is symmetric in `B` and `C`. -/
theorem omegaBC_comm {n : ℕ} (B C : Finset (Fin n)) : omegaBC B C = omegaBC C B := by
  rw [omegaBC_def, omegaBC_def, Finset.inter_comm B C, Finset.union_comm B C]
  ac_rfl

end OmegaBC

section FiberCounting

/-- The set `Q_w` of pairs `(u, v) ∈ S_n × S_n` with `u(C) = D`, `v(A) = B`, and `u * v = w`. -/
noncomputable def productFibers {n : ℕ} (A B C D : Finset (Fin n))
    (w : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p ↦ C.image p.1 = D ∧ A.image p.2 = B ∧ p.1 * p.2 = w

theorem productFibers_def {n : ℕ} (A B C D : Finset (Fin n)) (w : Equiv.Perm (Fin n)) :
    productFibers A B C D w =
      Finset.univ.filter (fun p ↦ C.image p.1 = D ∧ A.image p.2 = B ∧ p.1 * p.2 = w) := by
  classical
  rw [productFibers]

@[simp]
theorem mem_productFibers {n : ℕ} (A B C D : Finset (Fin n)) (w : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    p ∈ productFibers A B C D w ↔ C.image p.1 = D ∧ A.image p.2 = B ∧ p.1 * p.2 = w := by
  classical
  rw [productFibers]
  simp

private lemma blockApply_eq {n m : ℕ} {X Y : SetDecomp n m}
    (g : ∀ i : Fin m, { x // x ∈ X.blocks i } ≃ { y // y ∈ Y.blocks i })
    {x : Fin n} {i : Fin m} (hx : x ∈ X.blocks i) :
    (g (X.blockOf x) ⟨x, X.mem_blocks_blockOf x⟩).1 = (g i ⟨x, hx⟩).1 := by
  obtain rfl := X.blockOf_eq_iff.mpr hx
  rfl

private lemma blockApply_mem {n m : ℕ} {X Y : SetDecomp n m}
    (g : ∀ i : Fin m, { x // x ∈ X.blocks i } ≃ { y // y ∈ Y.blocks i })
    {x : Fin n} {i : Fin m} (hx : x ∈ X.blocks i) :
    (g (X.blockOf x) ⟨x, X.mem_blocks_blockOf x⟩).1 ∈ Y.blocks i := by
  obtain rfl := X.blockOf_eq_iff.mpr hx
  exact (g (X.blockOf x) ⟨x, X.mem_blocks_blockOf x⟩).2

private lemma blockSymm_eq {n m : ℕ} {X Y : SetDecomp n m}
    (g : ∀ i : Fin m, { x // x ∈ X.blocks i } ≃ { y // y ∈ Y.blocks i })
    {y : Fin n} {j : Fin m} (hy : y ∈ Y.blocks j) :
    ((g (Y.blockOf y)).symm ⟨y, Y.mem_blocks_blockOf y⟩).1 = ((g j).symm ⟨y, hy⟩).1 := by
  obtain rfl := Y.blockOf_eq_iff.mpr hy
  rfl

/-- The number of permutations `u ∈ S_n` sending set decomposition `X` to `Y` of matching block
sizes is `∏ i, |X_i|!`. -/
theorem card_perm_smul_eq {n m : ℕ} (X Y : SetDecomp n m)
    (hcard : ∀ i : Fin m, (X.blocks i).card = (Y.blocks i).card) :
    (Finset.univ.filter fun u : Equiv.Perm (Fin n) ↦ u • X = Y).card =
      ∏ i : Fin m, Nat.factorial (X.blocks i).card := by
  classical
  let eBlock : ∀ i : Fin m, { x // x ∈ X.blocks i } ≃ { y // y ∈ Y.blocks i } := fun i ↦
    Fintype.equivOfCardEq (by simp [hcard i])
  let Φ : { u : Equiv.Perm (Fin n) // u • X = Y } ≃
      ∀ i : Fin m, { x // x ∈ X.blocks i } ≃ { y // y ∈ Y.blocks i } :=
    { toFun := fun ⟨u, hu⟩ i ↦
        Equiv.ofBijective
          (fun x : { x // x ∈ X.blocks i } ↦
            ⟨u x.1, by
              have hblk : (u • X).blocks i = Y.blocks i :=
                congrArg (fun S : SetDecomp n m ↦ S.blocks i) hu
              rw [← hblk, SetDecomp.blocks_smul]
              exact Finset.mem_image_of_mem u x.2⟩)
          ⟨fun a b hab ↦ Subtype.ext (u.injective (congrArg Subtype.val hab)),
           fun y ↦ by
            have hy : y.1 ∈ (u • X).blocks i := by
              have hblk : (u • X).blocks i = Y.blocks i :=
                congrArg (fun S : SetDecomp n m ↦ S.blocks i) hu
              rw [hblk]
              exact y.2
            rw [SetDecomp.blocks_smul] at hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, hux⟩
            exact ⟨⟨x, hx⟩, Subtype.ext hux⟩⟩
      invFun := fun g ↦
        ⟨{ toFun := fun x ↦ (g (X.blockOf x) ⟨x, X.mem_blocks_blockOf x⟩).1
           invFun := fun y ↦ ((g (Y.blockOf y)).symm ⟨y, Y.mem_blocks_blockOf y⟩).1
           left_inv := fun x ↦ by
             dsimp only
             have hmem : (g (X.blockOf x) ⟨x, X.mem_blocks_blockOf x⟩).1 ∈
                 Y.blocks (X.blockOf x) :=
               (g (X.blockOf x) ⟨x, X.mem_blocks_blockOf x⟩).2
             rw [blockSymm_eq g hmem]
             simp
           right_inv := fun y ↦ by
             dsimp only
             have hmem : ((g (Y.blockOf y)).symm ⟨y, Y.mem_blocks_blockOf y⟩).1 ∈
                 X.blocks (Y.blockOf y) :=
               ((g (Y.blockOf y)).symm ⟨y, Y.mem_blocks_blockOf y⟩).2
             rw [blockApply_eq g hmem]
             simp },
         by
          ext i y
          simp only [SetDecomp.blocks_smul, Finset.mem_image, Equiv.coe_fn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact blockApply_mem g hx
          · intro hy
            refine ⟨((g i).symm ⟨y, hy⟩).1, ((g i).symm ⟨y, hy⟩).2, ?_⟩
            rw [blockApply_eq g ((g i).symm ⟨y, hy⟩).2]
            simp⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        ext x
        rfl
      right_inv := fun g ↦ by
        funext i
        apply Equiv.ext
        intro x
        apply Subtype.ext
        dsimp only [Equiv.coe_fn_mk, Equiv.ofBijective_apply]
        exact blockApply_eq g x.2 }
  let Ψ : (∀ i : Fin m, { x // x ∈ X.blocks i } ≃ { y // y ∈ Y.blocks i }) ≃
      ∀ i : Fin m, Equiv.Perm { x // x ∈ X.blocks i } :=
    Equiv.piCongrRight fun i ↦ Equiv.equivCongr (Equiv.refl _) (eBlock i).symm
  rw [← Fintype.card_coe]
  have hfin : Fintype.card { u : Equiv.Perm (Fin n) // u • X = Y } =
      Fintype.card (Finset.univ.filter fun u : Equiv.Perm (Fin n) ↦ u • X = Y) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← hfin, Fintype.card_congr (Φ.trans Ψ), Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_coe]

/-- Part (a) of Lemma `lem.Nabla.prod0.a`: if `|w(A) ∩ D| ≠ |B ∩ C|`, then `|Q_w| = 0`. -/
theorem card_productFibers_eq_zero {n : ℕ} {A B C D : Finset (Fin n)} {w : Equiv.Perm (Fin n)}
    (h : (A.image w ∩ D).card ≠ (B ∩ C).card) :
    (productFibers A B C D w).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨u, v⟩ huv
  rcases (mem_productFibers A B C D w (u, v)).mp huv with ⟨huC, hvA, huv⟩
  have hset : A.image w ∩ D = (B ∩ C).image u := by
    calc
      A.image w ∩ D = A.image (u * v) ∩ C.image u := by rw [huv, huC]
      _ = (A.image v).image u ∩ C.image u := by
            congr 1
            rw [Finset.image_image]
            rfl
      _ = B.image u ∩ C.image u := by rw [hvA]
      _ = (B ∩ C).image u := (Finset.image_inter B C u.injective).symm
  apply h
  rw [hset, Finset.card_image_of_injective _ u.injective]

private def fourPartBlocks {n : ℕ} (X Y : Finset (Fin n)) (i : Fin 4) : Finset (Fin n) :=
  match i with
  | 0 => X ∩ Y
  | 1 => X \ Y
  | 2 => Y \ X
  | 3 => (X ∪ Y)ᶜ

private def fourPart {n : ℕ} (X Y : Finset (Fin n)) : SetDecomp n 4 where
  blocks := fourPartBlocks X Y
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (rw [Finset.disjoint_left]
         intro z hz1 hz2
         simp only [fourPartBlocks, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
           Finset.mem_union] at hz1 hz2
         tauto)
  biUnion_eq_univ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hzX : z ∈ X <;> by_cases hzY : z ∈ Y
    · exact ⟨0, by simp [fourPartBlocks, hzX, hzY]⟩
    · exact ⟨1, by simp [fourPartBlocks, hzX, hzY]⟩
    · exact ⟨2, by simp [fourPartBlocks, hzX, hzY]⟩
    · exact ⟨3, by simp [fourPartBlocks, hzX, hzY]⟩

private lemma smul_fourPart_eq_iff {n : ℕ} (u : Equiv.Perm (Fin n))
    (B C W D : Finset (Fin n)) :
    u • fourPart B C = fourPart W D ↔ C.image u = D ∧ B.image u = W := by
  constructor
  · intro h
    have h0 : (B ∩ C).image u = W ∩ D := congrArg (fun S : SetDecomp n 4 ↦ S.blocks 0) h
    have h1 : (B \ C).image u = W \ D := congrArg (fun S : SetDecomp n 4 ↦ S.blocks 1) h
    have h2 : (C \ B).image u = D \ W := congrArg (fun S : SetDecomp n 4 ↦ S.blocks 2) h
    constructor
    · calc
        C.image u = ((B ∩ C) ∪ (C \ B)).image u := by
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        _ = (B ∩ C).image u ∪ (C \ B).image u := Finset.image_union _ _
        _ = (W ∩ D) ∪ (D \ W) := by rw [h0, h2]
        _ = D := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
    · calc
        B.image u = ((B ∩ C) ∪ (B \ C)).image u := by
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        _ = (B ∩ C).image u ∪ (B \ C).image u := Finset.image_union _ _
        _ = (W ∩ D) ∪ (W \ D) := by rw [h0, h1]
        _ = W := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
  · rintro ⟨huC, huB⟩
    ext i x
    fin_cases i
    · change x ∈ (B ∩ C).image u ↔ x ∈ W ∩ D
      rw [Finset.image_inter B C u.injective, huB, huC]
    · change x ∈ (B \ C).image u ↔ x ∈ W \ D
      rw [Finset.image_sdiff B C u.injective, huB, huC]
    · change x ∈ (C \ B).image u ↔ x ∈ D \ W
      rw [Finset.image_sdiff C B u.injective, huC, huB]
    · change x ∈ (B ∪ C)ᶜ.image u ↔ x ∈ (W ∪ D)ᶜ
      have himg : (B ∪ C)ᶜ.image u = ((B ∪ C).image u)ᶜ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_compl]
        constructor
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
          exact ha (u.injective hba ▸ hb)
        · intro hy
          exact ⟨u⁻¹ y, fun ha ↦ hy ⟨u⁻¹ y, ha, by simp⟩, by simp⟩
      rw [himg, Finset.image_union, huB, huC]

/-- Part (b) of Lemma `lem.Nabla.prod0.a`: if `|A| = |B|`, `|C| = |D|`, and `|w(A) ∩ D| = |B ∩ C|`,
then `|Q_w| = ω_{B,C}`. -/
theorem card_productFibers_eq_omegaBC {n : ℕ} {A B C D : Finset (Fin n)} {w : Equiv.Perm (Fin n)}
    (hAB : A.card = B.card) (hCD : C.card = D.card)
    (h : (A.image w ∩ D).card = (B ∩ C).card) :
    (productFibers A B C D w).card = omegaBC B C := by
  classical
  have hWcard : (A.image w).card = B.card := by
    rw [Finset.card_image_of_injective _ w.injective, hAB]
  have h1 : (B \ C).card = (A.image w \ D).card := by
    have hBC := Finset.card_sdiff_add_card_inter B C
    have hWD := Finset.card_sdiff_add_card_inter (A.image w) D
    omega
  have h2 : (C \ B).card = (D \ A.image w).card := by
    have hCB := Finset.card_sdiff_add_card_inter C B
    have hDW := Finset.card_sdiff_add_card_inter D (A.image w)
    rw [Finset.inter_comm C B] at hCB
    rw [Finset.inter_comm D (A.image w)] at hDW
    omega
  have h3 : (B ∪ C)ᶜ.card = (A.image w ∪ D)ᶜ.card := by
    have hu1 : (B ∪ C).card = (B ∩ C).card + (B \ C).card + (C \ B).card := by
      have := Finset.card_union_add_card_inter B C
      have := Finset.card_sdiff_add_card_inter B C
      have hCB := Finset.card_sdiff_add_card_inter C B
      rw [Finset.inter_comm C B] at hCB
      omega
    have hu2 : (A.image w ∪ D).card =
        (A.image w ∩ D).card + (A.image w \ D).card + (D \ A.image w).card := by
      have := Finset.card_union_add_card_inter (A.image w) D
      have := Finset.card_sdiff_add_card_inter (A.image w) D
      have hDW := Finset.card_sdiff_add_card_inter D (A.image w)
      rw [Finset.inter_comm D (A.image w)] at hDW
      omega
    have hc1 := Finset.card_compl (B ∪ C)
    have hc2 := Finset.card_compl (A.image w ∪ D)
    omega
  have hblocks : ∀ i : Fin 4,
      ((fourPart B C).blocks i).card = ((fourPart (A.image w) D).blocks i).card := by
    intro i
    fin_cases i
    · exact h.symm
    · exact h1
    · exact h2
    · exact h3
  have hcount :
      (Finset.univ.filter fun u : Equiv.Perm (Fin n) ↦
          u • fourPart B C = fourPart (A.image w) D).card =
        omegaBC B C := by
    rw [card_perm_smul_eq (fourPart B C) (fourPart (A.image w) D) hblocks,
      Fin.prod_univ_four]
    dsimp [fourPart, fourPartBlocks]
    rw [omegaBC_def]
  have hbij :
      (productFibers A B C D w).card =
        (Finset.univ.filter fun u : Equiv.Perm (Fin n) ↦
          u • fourPart B C = fourPart (A.image w) D).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      rcases (mem_productFibers A B C D w (u, v)).mp huv with ⟨huC, hvA, huv⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, (smul_fourPart_eq_iff u B C (A.image w) D).mpr ⟨huC, ?_⟩⟩
      calc
        B.image u = (A.image v).image u := by rw [hvA]
        _ = A.image (u * v) := by
          rw [Finset.image_image]
          rfl
        _ = A.image w := by rw [huv]
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
      rcases (mem_productFibers A B C D w (u₁, v₁)).mp h₁ with ⟨_, _, huv₁⟩
      rcases (mem_productFibers A B C D w (u₂, v₂)).mp h₂ with ⟨_, _, huv₂⟩
      ext : 1
      · exact hu
      · have hmul : u₁ * v₁ = u₁ * v₂ := huv₁.trans (huv₂.symm.trans (by rw [hu]))
        exact mul_left_cancel hmul
    · intro u hu
      rcases (smul_fourPart_eq_iff u B C (A.image w) D).mp (Finset.mem_filter.mp hu).2 with
        ⟨huC, huB⟩
      refine ⟨(u, u⁻¹ * w), (mem_productFibers A B C D w (u, u⁻¹ * w)).mpr ⟨huC, ?_, ?_⟩, rfl⟩
      · have h1' := congrArg (Finset.image (u⁻¹ : Equiv.Perm (Fin n))) huB
        rw [Finset.image_image, Finset.image_image] at h1'
        have hid : ((u⁻¹ : Equiv.Perm (Fin n)) ∘ u) = id := funext (by simp)
        rw [hid, Finset.image_id] at h1'
        exact h1'.symm
      · simp
  exact hbij.trans hcount

end FiberCounting

section BinomialIdentities

/-- Lemma `lem.Nabla.prod0.bn`: alternating binomial sum
`∑_{r=0}^n (-1)^{r-k} * C(n, r) * C(r, k) = [n = k]`. -/
theorem sum_range_negOnePow_choose_mul_choose (n k : ℕ) :
    (∑ r ∈ Finset.range (n + 1),
        (Int.negOnePow ((r : ℤ) - k) : ℤ) * ((n.choose r * r.choose k : ℕ) : ℤ)) =
      if n = k then 1 else 0 := by
  by_cases hkn : k ≤ n
  · have hsplit : n + 1 = k + (n - k + 1) := by omega
    have hzero :
        (∑ x ∈ Finset.range k,
          (Int.negOnePow ((x : ℤ) - k) : ℤ) * ((n.choose x * x.choose k : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [Nat.choose_eq_zero_of_lt hx]
      simp
    have htail :
        (∑ x ∈ Finset.range (n - k + 1),
          (Int.negOnePow (((k + x : ℕ) : ℤ) - k) : ℤ) *
            ((n.choose (k + x) * (k + x).choose k : ℕ) : ℤ)) =
        ((n.choose k : ℕ) : ℤ) *
          ∑ x ∈ Finset.range (n - k + 1), ((-1 : ℤ) ^ x * ((n - k).choose x : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub : ((k + x : ℕ) : ℤ) - k = (x : ℤ) := by omega
      rw [hsub, Int.coe_negOnePow_natCast]
      have hmul := Nat.choose_mul (n := n) (k := k + x) (s := k) (Nat.le_add_right k x)
      rw [Nat.add_sub_cancel_left] at hmul
      push_cast [hmul]
      ring
    rw [hsplit, Finset.sum_range_add, hzero, zero_add, htail, Int.alternating_sum_range_choose]
    by_cases heq : n = k
    · subst heq
      simp
    · have hne : n - k ≠ 0 := by omega
      simp [heq, hne]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hne : n ≠ k := ne_of_lt hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hr hlt)]
    simp

/-- Lemma `lem.Nabla.prod0.b`: for any finite set `Z` and `k : ℕ`,
`∑_{U ⊆ Z} (-1)^{|U|-k} C(|U|, k) = [|Z| = k]`. -/
theorem sum_powerset_negOnePow_card_choose {α : Type*} (k : ℕ) (Z : Finset α) :
    (∑ U ∈ Z.powerset,
        (Int.negOnePow ((U.card : ℤ) - k) : ℤ) * (U.card.choose k : ℤ)) =
      if Z.card = k then 1 else 0 := by
  let f : ℕ → ℤ := fun r ↦ (Int.negOnePow ((r : ℤ) - k) : ℤ) * (r.choose k : ℤ)
  have h := Finset.sum_powerset_apply_card f (x := Z)
  rw [h, ← sum_range_negOnePow_choose_mul_choose Z.card k]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp [f]
  ring

end BinomialIdentities

section ProductRule

/-- Theorem `thm.Nabla.prod0` (a):
`∇_{D,C} * ∇_{B,A} = ω_{B,C} ∑_{|w(A) ∩ D| = |B ∩ C|} w` for `|A| = |B|` and `|C| = |D|`. -/
theorem nabla_mul_nabla_eq {k : Type*} [Semiring k] {n : ℕ}
    {A B C D : Finset (Fin n)} (hAB : A.card = B.card) (hCD : C.card = D.card) :
    nabla k D C * nabla k B A =
      omegaBC B C •
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ (A.image w ∩ D).card = (B ∩ C).card),
          MonoidAlgebra.single w (1 : k) := by
  classical
  ext w
  rw [nabla_def, nabla_def, Finset.sum_mul, MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hlhs :
      (∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦ C.image u = D),
        ∑ y ∈ Finset.univ.filter (fun v : Equiv.Perm (Fin n) ↦ A.image v = B),
          (MonoidAlgebra.single (x * y) (1 : k)).coeff w) =
        ((productFibers A B C D w).card : k) := by
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hcard :
        ∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦ C.image u = D),
          (Finset.univ.filter fun v : Equiv.Perm (Fin n) ↦ A.image v = B ∧ x * v = w).card =
        (productFibers A B C D w).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hu, hv⟩
        exact (mem_productFibers A B C D w (u, v)).mpr
          ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · intro ⟨u, v⟩ hp
        rcases (mem_productFibers A B C D w (u, v)).mp hp with ⟨hu, hv, huv⟩
        exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, huv⟩⟩, rfl⟩
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦ C.image u = D),
          ((Finset.univ.filter fun y : Equiv.Perm (Fin n) ↦
              A.image y = B ∧ x * y = w).card : k)) =
        ((∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦ C.image u = D),
            (Finset.univ.filter fun y : Equiv.Perm (Fin n) ↦
              A.image y = B ∧ x * y = w).card : ℕ) : k) := by
      push_cast
      rfl
    have hinner :
        (∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦ C.image u = D),
          ∑ y ∈ Finset.univ.filter (fun v : Equiv.Perm (Fin n) ↦ A.image v = B),
            if x * y = w then (1 : k) else 0) =
        ∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦ C.image u = D),
          ((Finset.univ.filter fun y : Equiv.Perm (Fin n) ↦
            A.image y = B ∧ x * y = w).card : k) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.filter_filter]
    rw [hinner, hsum, hcard]
  have hrhs :
      (omegaBC B C : k) *
        ∑ u ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦
            (A.image u ∩ D).card = (B ∩ C).card),
          (MonoidAlgebra.single u (1 : k)).coeff w =
        if (A.image w ∩ D).card = (B ∩ C).card then (omegaBC B C : k) else 0 := by
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hw : (A.image w ∩ D).card = (B ∩ C).card
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn), Finset.sum_eq_single w]
      · simp
      · intro u _ hu
        simp [hu]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) hnot
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw)]
      have h0 :
          (∑ u ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦
              (A.image u ∩ D).card = (B ∩ C).card),
            if u = w then (1 : k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hne : u ≠ w := fun heq ↦ hw (heq ▸ (Finset.mem_filter.mp hu).2)
        simp [hne]
      rw [h0, mul_zero]
  rw [hlhs, hrhs]
  by_cases hw : (A.image w ∩ D).card = (B ∩ C).card
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn), card_productFibers_eq_omegaBC hAB hCD hw]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw), card_productFibers_eq_zero hw, Nat.cast_zero]

/-- Theorem `thm.Nabla.prod0` (b):
`∇_{D,C} * ∇_{B,A} = ω_{B,C} ∑_{U⊆D, V⊆A, |U|=|V|} (-1)^{|U|-|B∩C|} C(|U|,|B∩C|) ∇_{U,V}`
when `|A| = |B|` and `|C| = |D|`. -/
theorem nabla_mul_nabla_eq_sum_nabla {k : Type*} [CommRing k] {n : ℕ}
    {A B C D : Finset (Fin n)} (hAB : A.card = B.card) (hCD : C.card = D.card) :
    nabla k D C * nabla k B A =
      omegaBC B C •
        ∑ U ∈ D.powerset, ∑ V ∈ A.powerset.filter (fun V ↦ U.card = V.card),
          ((Int.negOnePow ((U.card : ℤ) - (B ∩ C).card) : ℤ) *
            (U.card.choose (B ∩ C).card : ℤ) : ℤ) • nabla k U V := by
  classical
  rw [nabla_mul_nabla_eq hAB hCD]
  congr 1
  ext w
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h1 :
      (∑ x ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin n) ↦
          (A.image u ∩ D).card = (B ∩ C).card),
        (MonoidAlgebra.single x (1 : k)).coeff w) =
      if (A.image w ∩ D).card = (B ∩ C).card then (1 : k) else 0 := by
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hw : (A.image w ∩ D).card = (B ∩ C).card
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn), Finset.sum_eq_single w]
      · simp
      · intro u _ hu
        simp [hu]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) hnot
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw)]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ w := fun heq ↦ hw (heq ▸ (Finset.mem_filter.mp hu).2)
      simp [hne]
  rw [h1]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
    coeff_nabla, zsmul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinner :
      (∑ U ∈ D.powerset,
        ∑ V ∈ A.powerset.filter (fun V ↦ U.card = V.card),
          if V.image w = U then
            (((Int.negOnePow ((U.card : ℤ) - (B ∩ C).card) : ℤ) *
              (U.card.choose (B ∩ C).card : ℤ) : ℤ) : k)
          else 0) =
      ∑ U ∈ (A.image w ∩ D).powerset,
        (((Int.negOnePow ((U.card : ℤ) - (B ∩ C).card) : ℤ) *
          (U.card.choose (B ∩ C).card : ℤ) : ℤ) : k) := by
    have hsplit :
        ∀ U ∈ D.powerset,
          (∑ V ∈ A.powerset.filter (fun V ↦ U.card = V.card),
            if V.image w = U then
              (((Int.negOnePow ((U.card : ℤ) - (B ∩ C).card) : ℤ) *
                (U.card.choose (B ∩ C).card : ℤ) : ℤ) : k)
            else 0) =
          if U ∈ (A.image w ∩ D).powerset then
            (((Int.negOnePow ((U.card : ℤ) - (B ∩ C).card) : ℤ) *
              (U.card.choose (B ∩ C).card : ℤ) : ℤ) : k)
          else 0 := by
      intro U hUD
      rw [Finset.mem_powerset] at hUD
      by_cases hUw : U ⊆ A.image w
      · have hmem : U ∈ (A.image w ∩ D).powerset :=
          Finset.mem_powerset.mpr (Finset.subset_inter hUw hUD)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]
        have hVmem : U.image (w⁻¹ : Equiv.Perm (Fin n)) ∈
            A.powerset.filter (fun V ↦ U.card = V.card) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_⟩
          · intro a ha
            rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp (hUw hu) with ⟨a', ha', ha'u⟩
            have hwa : w⁻¹ u = a' := by simp [← ha'u]
            rwa [hwa]
          · rw [Finset.card_image_of_injective _ (w⁻¹ : Equiv.Perm (Fin n)).injective]
        rw [Finset.sum_eq_single (U.image (w⁻¹ : Equiv.Perm (Fin n)))]
        · have himg : (U.image (w⁻¹ : Equiv.Perm (Fin n))).image w = U := by
            rw [Finset.image_image]
            ext x
            simp
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd himg hn)]
        · intro V _ hVne
          have hnot : V.image w ≠ U := by
            intro himg
            apply hVne
            rw [← himg, Finset.image_image]
            ext x
            simp
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
        · intro hnot
          exact absurd hVmem hnot
      · have hnotmem : U ∉ (A.image w ∩ D).powerset := fun hm ↦
          hUw ((Finset.mem_powerset.mp hm).trans Finset.inter_subset_left)
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotmem)]
        refine Finset.sum_eq_zero fun V hV ↦ ?_
        have hVA : V ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
        have hnot : V.image w ≠ U := fun heq ↦ hUw (heq ▸ Finset.image_subset_image hVA)
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.powerset_mono.mpr Finset.inter_subset_right)]
  rw [hinner]
  have hcast := congrArg (Int.cast (R := k))
    (sum_powerset_negOnePow_card_choose (B ∩ C).card (A.image w ∩ D))
  push_cast at hcast ⊢
  rw [← hcast]

/-- Theorem `thm.Nabla.prod0` (c):
`∇_{D,C} * ∇_{B,A} = ω_{B,C} ∑_{V ⊆ A} (-1)^{|V|-|B∩C|} C(|V|,|B∩C|) ∇̃_{D,V}`
when `|A| = |B|` and `|C| = |D|`. -/
theorem nabla_mul_nabla_eq_sum_tildeNabla {k : Type*} [CommRing k] {n : ℕ}
    {A B C D : Finset (Fin n)} (hAB : A.card = B.card) (hCD : C.card = D.card) :
    nabla k D C * nabla k B A =
      omegaBC B C •
        ∑ V ∈ A.powerset,
          ((Int.negOnePow ((V.card : ℤ) - (B ∩ C).card) : ℤ) *
            (V.card.choose (B ∩ C).card : ℤ) : ℤ) • tildeNabla k D V := by
  classical
  rw [nabla_mul_nabla_eq_sum_nabla hAB hCD]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  have hrw :
      (∑ U ∈ D.powerset,
        if U.card = V.card then
          ((Int.negOnePow ((U.card : ℤ) - (B ∩ C).card) : ℤ) *
            (U.card.choose (B ∩ C).card : ℤ) : ℤ) • nabla k U V
        else 0) =
      ∑ U ∈ D.powersetCard V.card,
        ((Int.negOnePow ((V.card : ℤ) - (B ∩ C).card) : ℤ) *
          (V.card.choose (B ∩ C).card : ℤ) : ℤ) • nabla k U V := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    split_ifs with hUV
    · rw [hUV]
    · rfl
  rw [hrw, ← Finset.smul_sum, tildeNabla_eq_sum_nabla]

end ProductRule

end Papers.arxiv_2507_22386
