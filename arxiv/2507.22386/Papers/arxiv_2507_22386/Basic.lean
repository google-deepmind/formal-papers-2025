module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

/-!
# Rook Sums, Row-to-Row Sums, and Antisymmetrizers in `k[S_n]`

Basic definitions and elementary properties from Darij Grinberg, *Rook sums in the symmetric
group algebra* (`arXiv:2507.22386`), covering Section 1.1 (antipode, rectangular rook sums) and
Section 2.1 (set decompositions, set compositions, row-to-row sums, and antisymmetrizers).
Zero-indexed `[n] ≃ Fin n` is used throughout.

## Main declarations

* **Antipode**: `antipodeOpp`, `antipode`, `antipode_single`, `antipode_of`, `antipode_one`,
  `antipode_mul`, `antipode_antipode`, `coeff_antipode`, `antipode_bijective`,
  `antipode_signTwist`.
* **Rectangular rook sums**: `nabla`, `tildeNabla`, `nabla_def`, `tildeNabla_def`, `coeff_nabla`,
  `coeff_tildeNabla`, `nabla_eq_zero_of_card_ne`, `tildeNabla_eq_zero_of_card_lt`,
  `tildeNabla_eq_sum_nabla`, `nabla_compl`, `nabla_eq_tildeNabla_of_card_eq`,
  `antipode_nabla`, `antipode_tildeNabla`, `single_mul_nabla`, `single_mul_tildeNabla`,
  `nabla_mul_single`, `tildeNabla_mul_single`.
* **Set decompositions and row-to-row sums**: `SetDecomp`, `SetDecomp.IsComposition`,
  `SetDecomp.existsUnique_mem_blocks`, `SetDecomp.blockOf`, `SetDecomp.mem_blocks_blockOf`,
  `SetDecomp.blockOf_eq_iff`, `SetDecomp.instMulAction`, `SetDecomp.blocks_smul`,
  `SetDecomp.isComposition_smul`, `SetDecomp.smul_eq_iff_blocks`, `SetDecomp.relabelBlocks`,
  `SetDecomp.blocks_relabelBlocks`, `SetDecomp.smul_relabelBlocks`, `SetDecomp.restrictBlocks`,
  `SetDecomp.blocks_restrictBlocks`, `SetDecomp.padRight`, `SetDecomp.blocks_padRight`,
  `SetDecomp.ofSubset`, `SetDecomp.blocks_ofSubset_zero`, `SetDecomp.blocks_ofSubset_one`,
  `SetDecomp.nonemptyIndices`, `SetDecomp.removeEmpty`, `SetDecomp.removeEmpty_isComposition`,
  `SetDecomp.smul_ofSubset_eq_iff`, `rowNabla`, `rowNabla_def`, `coeff_rowNabla`,
  `rowNabla_eq_zero_of_exists_card_ne`, `rowNabla_relabelBlocks`, `rowNabla_restrictBlocks`,
  `rowNabla_padRight`, `antipode_rowNabla`, `rowNabla_ofSubset`, `single_mul_rowNabla`,
  `rowNabla_mul_single`, `single_mul_rowNabla_mul_single`.
* **Antisymmetrizers**: `antipode_antisymmetrizerOn`, `single_mul_antisymmetrizerOn`,
  `antisymmetrizerOn_eq_erase_mul`, `antisymmetrizerOn_exists_mul_right`,
  `antisymmetrizerOn_mul_submodule_mono`.

## Source correspondence

* `rooksn.tex`:
  - Section 1.1 (`lines 404–440`): `antipodeOpp`, `antipode`, `nabla`, `tildeNabla`.
  - Proposition `prop.Nabla.simple` (`lines 443–487`): `nabla_eq_zero_of_card_ne`,
    `tildeNabla_eq_zero_of_card_lt`, `tildeNabla_eq_sum_nabla`, `nabla_compl`,
    `nabla_eq_tildeNabla_of_card_eq`, `antipode_nabla`, `antipode_tildeNabla`,
    `single_mul_nabla`, `single_mul_tildeNabla`, `nabla_mul_single`, `tildeNabla_mul_single`.
  - Section 2.1.1 (`lines 2164–2219`): `SetDecomp`, `SetDecomp.IsComposition`,
    `SetDecomp.removeEmpty`, `rowNabla`.
  - Proposition `prop.row.simple` (`lines 2222–2249`):
    `rowNabla_eq_zero_of_exists_card_ne`, `rowNabla_relabelBlocks`, `rowNabla_restrictBlocks`,
    `antipode_rowNabla`.
  - Proposition `prop.row.rook` (`lines 2344–2350`): `rowNabla_ofSubset`.
  - Proposition `prop.uNabv` (`lines 2425–2435`): `single_mul_rowNabla`,
    `rowNabla_mul_single`, `single_mul_rowNabla_mul_single`.
  - Section 2.1.2 (`lines 2477–2500`): `TauCeti.antisymmetrizerOn`,
    `antipode_antisymmetrizerOn`.
  - Proposition `prop.wNab-U` (`lines 2504–2511`): `single_mul_antisymmetrizerOn`.
  - Proposition `prop.Nab-UV` (`lines 2558–2562`):
    `antisymmetrizerOn_exists_mul_right`, `antisymmetrizerOn_mul_submodule_mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators MonoidAlgebra

section Antipode

variable (k : Type*) [CommSemiring k] (n : ℕ)

/-- The antipode `S : k[S_n] →ₐ[k] k[S_n]ᵐᵒᵖ` sending each permutation `w` to `op w⁻¹`. -/
noncomputable def antipodeOpp :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k]
      (MonoidAlgebra k (Equiv.Perm (Fin n)))ᵐᵒᵖ :=
  MonoidAlgebra.lift k (MonoidAlgebra k (Equiv.Perm (Fin n)))ᵐᵒᵖ (Equiv.Perm (Fin n))
    { toFun := fun w ↦ MulOpposite.op (MonoidAlgebra.single w⁻¹ (1 : k))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun u v ↦ by
        simp [mul_inv_rev, ← MulOpposite.op_mul, MonoidAlgebra.single_mul_single] }

/-- The antipode `S : k[S_n] →ₗ[k] k[S_n]` sending each permutation `w` to `w⁻¹`. -/
noncomputable def antipode :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k]
      MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp (antipodeOpp k n).toLinearMap

variable {k n}

@[simp]
theorem antipode_single (w : Equiv.Perm (Fin n)) (r : k) :
    antipode k n (MonoidAlgebra.single w r) = MonoidAlgebra.single w⁻¹ r := by
  simp [antipode, antipodeOpp, MonoidAlgebra.smul_single]

theorem antipode_of (w : Equiv.Perm (Fin n)) :
    antipode k n (MonoidAlgebra.of k (Equiv.Perm (Fin n)) w) =
      MonoidAlgebra.of k (Equiv.Perm (Fin n)) w⁻¹ := by
  simp [MonoidAlgebra.of_apply]

@[simp]
theorem antipode_one : antipode k n (1 : MonoidAlgebra k (Equiv.Perm (Fin n))) = 1 := by
  simp [MonoidAlgebra.one_def]

/-- The antipode reverses multiplication in `k[S_n]`. -/
theorem antipode_mul (x y : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    antipode k n (x * y) = antipode k n y * antipode k n x := by
  change MulOpposite.unop (antipodeOpp k n (x * y)) =
    MulOpposite.unop (antipodeOpp k n y) * MulOpposite.unop (antipodeOpp k n x)
  rw [map_mul, MulOpposite.unop_mul]

@[simp]
theorem antipode_antipode (x : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    antipode k n (antipode k n x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of w => simp
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]

@[simp]
theorem coeff_antipode (x : MonoidAlgebra k (Equiv.Perm (Fin n))) (w : Equiv.Perm (Fin n)) :
    (antipode k n x).coeff w = x.coeff w⁻¹ := by
  induction x using MonoidAlgebra.induction_on with
  | of u =>
    rw [antipode_of, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have heq : u⁻¹ = w ↔ u = w⁻¹ := by rw [inv_eq_iff_eq_inv, eq_comm]
    simp only [heq]
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]

/-- The antipode on `k[S_n]` is bijective. -/
theorem antipode_bijective : Function.Bijective (antipode k n) :=
  Function.Involutive.bijective antipode_antipode

/-- The antipode commutes with the sign-twist automorphism `TauCeti.signTwist`. -/
theorem antipode_signTwist {R : Type*} [CommRing R]
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    antipode R n (TauCeti.signTwist R (Fin n) x) =
      TauCeti.signTwist R (Fin n) (antipode R n x) := by
  ext w
  simp [TauCeti.coeff_signTwist, Equiv.Perm.sign_inv]

end Antipode

section RectangularRookSums

variable (k : Type*) [Semiring k] {n : ℕ}

/-- The rectangular rook sum `∇_{B,A} = ∑_{w ∈ S_n, w(A) = B} w` in `k[S_n]`. -/
@[expose]
noncomputable def nabla (B A : Finset (Fin n)) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ A.image w = B),
    MonoidAlgebra.single w (1 : k)

/-- The subset rectangular rook sum `∇̃_{B,A} = ∑_{w ∈ S_n, w(A) ⊆ B} w` in `k[S_n]`. -/
@[expose]
noncomputable def tildeNabla (B A : Finset (Fin n)) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ A.image w ⊆ B),
    MonoidAlgebra.single w (1 : k)

variable {k}

theorem nabla_def (B A : Finset (Fin n)) :
    nabla k B A =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ A.image w = B),
        MonoidAlgebra.single w (1 : k) := rfl

theorem tildeNabla_def (B A : Finset (Fin n)) :
    tildeNabla k B A =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ A.image w ⊆ B),
        MonoidAlgebra.single w (1 : k) := rfl

@[simp]
theorem coeff_nabla (B A : Finset (Fin n)) (w : Equiv.Perm (Fin n)) :
    (nabla k B A).coeff w = if A.image w = B then 1 else 0 := by
  classical
  rw [nabla_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp [MonoidAlgebra.coeff_single]
  · intro u _ hu
    simp [MonoidAlgebra.coeff_single, hu]

@[simp]
theorem coeff_tildeNabla (B A : Finset (Fin n)) (w : Equiv.Perm (Fin n)) :
    (tildeNabla k B A).coeff w = if A.image w ⊆ B then 1 else 0 := by
  classical
  rw [tildeNabla_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp [MonoidAlgebra.coeff_single]
  · intro u _ hu
    simp [MonoidAlgebra.coeff_single, hu]

/-- `∇_{B,A} = 0` when `|A| ≠ |B|`. -/
theorem nabla_eq_zero_of_card_ne {B A : Finset (Fin n)} (h : A.card ≠ B.card) :
    nabla k B A = 0 := by
  ext w
  have hne : A.image w ≠ B := fun himg ↦
    h ((Finset.card_image_of_injective A w.injective).symm.trans (congrArg Finset.card himg))
  simp [coeff_nabla, hne]

/-- `∇̃_{B,A} = 0` when `|B| < |A|`. -/
theorem tildeNabla_eq_zero_of_card_lt {B A : Finset (Fin n)} (h : B.card < A.card) :
    tildeNabla k B A = 0 := by
  ext w
  have hnot : ¬ A.image w ⊆ B := by
    intro himg
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective A w.injective] at hle
    omega
  simp [coeff_tildeNabla, hnot]

/-- `∇̃_{B,A} = ∑_{U ⊆ B, |U| = |A|} ∇_{U,A}`. -/
theorem tildeNabla_eq_sum_nabla (B A : Finset (Fin n)) :
    tildeNabla k B A = ∑ U ∈ B.powersetCard A.card, nabla k U A := by
  classical
  ext w
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hw : A.image w ⊆ B
  · have hmem : A.image w ∈ B.powersetCard A.card :=
      Finset.mem_powersetCard.mpr ⟨hw, Finset.card_image_of_injective A w.injective⟩
    have hsum : (∑ U ∈ B.powersetCard A.card, (nabla k U A).coeff w) = 1 := by
      rw [Finset.sum_eq_single_of_mem (A.image w) hmem]
      · simp [coeff_nabla]
      · intro U _ hne
        simp [coeff_nabla, hne.symm]
    rw [hsum, coeff_tildeNabla, ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn)]
  · have hsum : (∑ U ∈ B.powersetCard A.card, (nabla k U A).coeff w) = 0 := by
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have hne : A.image w ≠ U := fun heq ↦ hw (heq ▸ (Finset.mem_powersetCard.mp hU).1)
      simp [coeff_nabla, hne]
    rw [hsum, coeff_tildeNabla, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw)]

/-- `∇_{[n] \ B, [n] \ A} = ∇_{B,A}`. -/
theorem nabla_compl (B A : Finset (Fin n)) :
    nabla k Bᶜ Aᶜ = nabla k B A := by
  ext w
  have himg : Aᶜ.image w = Bᶜ ↔ A.image w = B := by
    rw [Finset.ext_iff, Finset.ext_iff]
    refine forall_congr' fun y ↦ ?_
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · intro h
      have h' := not_congr h
      push Not at h'
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact h'.mp fun b hb heq ↦ hb (w.injective heq ▸ ha)
      · intro hy
        by_contra hna
        exact h'.mpr hy (w⁻¹ y) (fun hmem ↦ hna ⟨w⁻¹ y, hmem, by simp⟩) (by simp)
    · intro h
      constructor
      · rintro ⟨a, ha, rfl⟩ hwb
        rcases h.mpr hwb with ⟨a', ha', hae⟩
        exact ha (w.injective hae ▸ ha')
      · intro hy
        exact ⟨w⁻¹ y, fun hwa ↦ hy (h.mp ⟨w⁻¹ y, hwa, by simp⟩), by simp⟩
  simp only [coeff_nabla, himg]

/-- `∇_{B,A} = ∇̃_{B,A}` when `|A| = |B|`. -/
theorem nabla_eq_tildeNabla_of_card_eq {B A : Finset (Fin n)} (h : A.card = B.card) :
    nabla k B A = tildeNabla k B A := by
  ext w
  have heq : A.image w = B ↔ A.image w ⊆ B :=
    ⟨le_of_eq, fun hs ↦ Finset.eq_of_subset_of_card_le hs
      (by rw [Finset.card_image_of_injective A w.injective, h])⟩
  simp only [coeff_nabla, coeff_tildeNabla, heq]

/-- Left multiplication by a permutation: `u * ∇_{B,A} = ∇_{u(B),A}`. -/
theorem single_mul_nabla (u : Equiv.Perm (Fin n)) (B A : Finset (Fin n)) :
    MonoidAlgebra.single u (1 : k) * nabla k B A = nabla k (B.image u) A := by
  ext w
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_nabla, coeff_nabla]
  have himg : A.image (u⁻¹ * w) = B ↔ A.image w = B.image u := by
    constructor
    · intro h
      have h' := congrArg (Finset.image u) h
      rwa [Finset.image_image,
        show ((u : Fin n → Fin n) ∘ (u⁻¹ * w : Equiv.Perm (Fin n))) = w from funext (by simp)]
        at h'
    · intro h
      have h' := congrArg (Finset.image (u⁻¹ : Equiv.Perm (Fin n))) h
      rwa [Finset.image_image, Finset.image_image,
        show ((u⁻¹ : Equiv.Perm (Fin n)) ∘ u) = id from funext (by simp),
        Finset.image_id] at h'
  simp only [himg]

/-- Left multiplication by a permutation on `∇̃`: `u * ∇̃_{B,A} = ∇̃_{u(B),A}`. -/
theorem single_mul_tildeNabla (u : Equiv.Perm (Fin n)) (B A : Finset (Fin n)) :
    MonoidAlgebra.single u (1 : k) * tildeNabla k B A = tildeNabla k (B.image u) A := by
  ext w
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_tildeNabla, coeff_tildeNabla]
  have hsub : A.image (u⁻¹ * w) ⊆ B ↔ A.image w ⊆ B.image u := by
    constructor
    · intro h x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨(u⁻¹ * w) a, h (Finset.mem_image.mpr ⟨a, ha, rfl⟩), by simp⟩
    · intro h x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) with ⟨b, hb, hbu⟩
      have hbw : (u⁻¹ * w) a = b := by simp [← hbu]
      rwa [hbw]
  simp only [hsub]

/-- Right multiplication by a permutation: `∇_{B,A} * u = ∇_{B, u⁻¹(A)}`. -/
theorem nabla_mul_single (B A : Finset (Fin n)) (u : Equiv.Perm (Fin n)) :
    nabla k B A * MonoidAlgebra.single u (1 : k) =
      nabla k B (A.image (u⁻¹ : Equiv.Perm (Fin n))) := by
  ext w
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, coeff_nabla, coeff_nabla]
  have himg : A.image (w * u⁻¹) = B ↔ (A.image (u⁻¹ : Equiv.Perm (Fin n))).image w = B := by
    rw [Finset.image_image]
    rfl
  simp only [himg]

/-- Right multiplication by a permutation on `∇̃`: `∇̃_{B,A} * u = ∇̃_{B, u⁻¹(A)}`. -/
theorem tildeNabla_mul_single (B A : Finset (Fin n)) (u : Equiv.Perm (Fin n)) :
    tildeNabla k B A * MonoidAlgebra.single u (1 : k) =
      tildeNabla k B (A.image (u⁻¹ : Equiv.Perm (Fin n))) := by
  ext w
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, coeff_tildeNabla, coeff_tildeNabla]
  have hsub : A.image (w * u⁻¹) ⊆ B ↔ (A.image (u⁻¹ : Equiv.Perm (Fin n))).image w ⊆ B := by
    rw [Finset.image_image]
    rfl
  simp only [hsub]

end RectangularRookSums

section AntipodeRookSums

variable {k : Type*} [CommSemiring k] {n : ℕ}

/-- `S(∇_{B,A}) = ∇_{A,B}`. -/
theorem antipode_nabla (B A : Finset (Fin n)) :
    antipode k n (nabla k B A) = nabla k A B := by
  ext w
  rw [coeff_antipode, coeff_nabla, coeff_nabla]
  have himg : A.image (w⁻¹ : Equiv.Perm (Fin n)) = B ↔ B.image w = A := by
    constructor
    · intro h
      have h' := congrArg (Finset.image w) h
      rw [Finset.image_image,
        show (⇑w ∘ ⇑(w⁻¹ : Equiv.Perm (Fin n))) = id from funext (by simp),
        Finset.image_id] at h'
      exact h'.symm
    · intro h
      have h' := congrArg (Finset.image (w⁻¹ : Equiv.Perm (Fin n))) h
      rw [Finset.image_image,
        show (⇑(w⁻¹ : Equiv.Perm (Fin n)) ∘ ⇑w) = id from funext (by simp),
        Finset.image_id] at h'
      exact h'.symm
  simp only [himg]

/-- `S(∇̃_{B,A}) = ∇̃_{[n] \ A, [n] \ B}`. -/
theorem antipode_tildeNabla (B A : Finset (Fin n)) :
    antipode k n (tildeNabla k B A) = tildeNabla k Aᶜ Bᶜ := by
  ext w
  rw [coeff_antipode, coeff_tildeNabla, coeff_tildeNabla]
  have hsub : A.image (w⁻¹ : Equiv.Perm (Fin n)) ⊆ B ↔ Bᶜ.image w ⊆ Aᶜ := by
    constructor
    · intro h a ha
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      rw [Finset.mem_compl] at hb ⊢
      intro hwb
      exact hb (h (Finset.mem_image.mpr ⟨w b, hwb, by simp⟩))
    · intro h b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      by_contra hnb
      have hmem : w ((w⁻¹ : Equiv.Perm (Fin n)) a) ∈ Aᶜ :=
        h (Finset.mem_image.mpr ⟨w⁻¹ a, Finset.mem_compl.mpr hnb, rfl⟩)
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Finset.mem_compl] at hmem
      exact hmem ha
  simp only [hsub]

end AntipodeRookSums

section SetDecompositions

/-- A set decomposition of `[n]` (`Fin n`) of length `m` is an `m`-tuple of pairwise disjoint
subsets of `Fin n` whose union is `Finset.univ`. -/
@[ext]
structure SetDecomp (n m : ℕ) where
  /-- The `i`-th block of the set decomposition. -/
  blocks : Fin m → Finset (Fin n)
  /-- Distinct blocks are disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- The union of all blocks is the whole set `Finset.univ`. -/
  biUnion_eq_univ : Finset.univ.biUnion blocks = Finset.univ

instance (n m : ℕ) : DecidableEq (SetDecomp n m) :=
  fun A B ↦ decidable_of_iff (A.blocks = B.blocks) SetDecomp.ext_iff.symm

namespace SetDecomp

variable {n m : ℕ}

/-- A set decomposition is a set composition if all its blocks are nonempty. -/
@[expose]
def IsComposition (A : SetDecomp n m) : Prop :=
  ∀ i : Fin m, (A.blocks i).Nonempty

instance (A : SetDecomp n m) : Decidable A.IsComposition :=
  inferInstanceAs (Decidable (∀ i : Fin m, (A.blocks i).Nonempty))

/-- Every element of `Fin n` lies in a unique block of a set decomposition `A`. -/
theorem existsUnique_mem_blocks (A : SetDecomp n m) (x : Fin n) :
    ∃! i : Fin m, x ∈ A.blocks i := by
  have hx : x ∈ Finset.univ.biUnion A.blocks := A.biUnion_eq_univ ▸ Finset.mem_univ x
  rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (A.pairwise_disjoint hji) hj hi

/-- Block index containing `x : Fin n` in `A : SetDecomp n m`. -/
def blockOf (A : SetDecomp n m) (x : Fin n) : Fin m :=
  Finset.univ.choose (fun i ↦ x ∈ A.blocks i) (by
    rcases A.existsUnique_mem_blocks x with ⟨i, hi, huniq⟩
    exact ⟨i, ⟨Finset.mem_univ i, hi⟩, fun j ⟨_, hj⟩ ↦ huniq j hj⟩)

@[simp]
theorem mem_blocks_blockOf (A : SetDecomp n m) (x : Fin n) :
    x ∈ A.blocks (A.blockOf x) :=
  (Finset.univ.choose_spec (fun i ↦ x ∈ A.blocks i) _).2

/-- `A.blockOf x = i` if and only if `x` lies in block `i` of `A`. -/
theorem blockOf_eq_iff (A : SetDecomp n m) {x : Fin n} {i : Fin m} :
    A.blockOf x = i ↔ x ∈ A.blocks i := by
  constructor
  · rintro rfl
    exact A.mem_blocks_blockOf x
  · intro hx
    exact (A.existsUnique_mem_blocks x).unique (A.mem_blocks_blockOf x) hx

/-- Left action of `S_n` on set decompositions of length `m` via `u • A = (u(A_i))`. -/
instance instMulAction : MulAction (Equiv.Perm (Fin n)) (SetDecomp n m) where
  smul u A :=
    { blocks := fun i ↦ (A.blocks i).image u
      pairwise_disjoint := fun _ _ hij ↦
        (Finset.disjoint_image u.injective).mpr (A.pairwise_disjoint hij)
      biUnion_eq_univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, iff_true]
        exact ⟨A.blockOf (u⁻¹ x), u⁻¹ x, A.mem_blocks_blockOf (u⁻¹ x), by simp⟩ }
  one_smul A := by
    ext i x
    simp [HSMul.hSMul, SMul.smul]
  mul_smul u v A := by
    ext i x
    simp [HSMul.hSMul, SMul.smul, Finset.image_image, Equiv.Perm.coe_mul]

@[simp]
theorem blocks_smul (u : Equiv.Perm (Fin n)) (A : SetDecomp n m) (i : Fin m) :
    (u • A).blocks i = (A.blocks i).image u := rfl

/-- The symmetric group action preserves set compositions. -/
theorem isComposition_smul (u : Equiv.Perm (Fin n)) {A : SetDecomp n m}
    (hA : A.IsComposition) : (u • A).IsComposition :=
  fun i ↦ (hA i).image u

/-- Two set decompositions `u • A` and `B` agree iff `u(A_i) = B_i` for every block `i`. -/
theorem smul_eq_iff_blocks (u : Equiv.Perm (Fin n)) (A B : SetDecomp n m) :
    u • A = B ↔ ∀ i : Fin m, (A.blocks i).image u = B.blocks i := by
  simp [SetDecomp.ext_iff, funext_iff]

/-- Permute the blocks of a set decomposition `A` by `σ : Equiv.Perm (Fin m)`. -/
@[expose]
def relabelBlocks (A : SetDecomp n m) (σ : Equiv.Perm (Fin m)) : SetDecomp n m where
  blocks i := A.blocks (σ i)
  pairwise_disjoint _ _ h := A.pairwise_disjoint (σ.injective.ne h)
  biUnion_eq_univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ⁻¹ (A.blockOf x), by simp⟩

@[simp]
theorem blocks_relabelBlocks (A : SetDecomp n m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (A.relabelBlocks σ).blocks i = A.blocks (σ i) := rfl

/-- Relabeling blocks commutes with the symmetric group action. -/
theorem smul_relabelBlocks (u : Equiv.Perm (Fin n)) (A : SetDecomp n m)
    (σ : Equiv.Perm (Fin m)) :
    u • A.relabelBlocks σ = (u • A).relabelBlocks σ := by
  ext i x
  simp only [blocks_smul, A.blocks_relabelBlocks, blocks_relabelBlocks]

/-- Restrict a set decomposition `A` along an injection `e : Fin m' ↪ Fin m` whose omitted blocks
are all empty. -/
@[expose]
def restrictBlocks {m' : ℕ} (A : SetDecomp n m) (e : Fin m' ↪ Fin m)
    (he : ∀ i : Fin m, i ∉ Set.range e → A.blocks i = ∅) : SetDecomp n m' where
  blocks j := A.blocks (e j)
  pairwise_disjoint _ _ h := A.pairwise_disjoint (e.injective.ne h)
  biUnion_eq_univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hmem : A.blockOf x ∈ Set.range e
    · rcases hmem with ⟨j, hj⟩
      exact ⟨j, by rw [hj]; exact A.mem_blocks_blockOf x⟩
    · exfalso
      have hemp := he (A.blockOf x) hmem
      have hmemx := A.mem_blocks_blockOf x
      rw [hemp] at hmemx
      simp at hmemx

@[simp]
theorem blocks_restrictBlocks {m' : ℕ} (A : SetDecomp n m) (e : Fin m' ↪ Fin m)
    (he : ∀ i : Fin m, i ∉ Set.range e → A.blocks i = ∅) (j : Fin m') :
    (A.restrictBlocks e he).blocks j = A.blocks (e j) := rfl

/-- Extend a set decomposition `A` of length `m` to length `m' ≥ m` by appending empty blocks. -/
@[expose]
def padRight {m' : ℕ} (A : SetDecomp n m) (hm : m ≤ m') : SetDecomp n m' where
  blocks j := if hj : (j : ℕ) < m then A.blocks ⟨j, hj⟩ else ∅
  pairwise_disjoint i j hij := by
    dsimp only
    split_ifs with hi hj
    · exact A.pairwise_disjoint fun heq ↦
        hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  biUnion_eq_univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨⟨(A.blockOf x : ℕ), Nat.lt_of_lt_of_le (A.blockOf x).isLt hm⟩, ?_⟩
    simp [(A.blockOf x).isLt]

@[simp]
theorem blocks_padRight {m' : ℕ} (A : SetDecomp n m) (hm : m ≤ m') (j : Fin m') :
    (A.padRight hm).blocks j = if hj : (j : ℕ) < m then A.blocks ⟨j, hj⟩ else ∅ := rfl

/-- The two-block set decomposition `(A, [n] \ A)` associated to a subset `A ⊆ [n]`. -/
@[expose]
def ofSubset (A : Finset (Fin n)) : SetDecomp n 2 where
  blocks i := if i = 0 then A else Aᶜ
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij
  biUnion_eq_univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ A
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩

@[simp]
theorem blocks_ofSubset_zero (A : Finset (Fin n)) : (ofSubset A).blocks 0 = A := rfl

@[simp]
theorem blocks_ofSubset_one (A : Finset (Fin n)) : (ofSubset A).blocks 1 = Aᶜ := rfl

/-- The finset of indices of nonempty blocks in a set decomposition `A`. -/
@[expose]
noncomputable def nonemptyIndices (A : SetDecomp n m) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ (A.blocks i).Nonempty

/-- Remove all empty blocks of a set decomposition `A`, producing a set composition. -/
noncomputable def removeEmpty (A : SetDecomp n m) :
    SetDecomp n A.nonemptyIndices.card :=
  A.restrictBlocks (A.nonemptyIndices.orderEmbOfFin rfl).toEmbedding fun i hi ↦ by
    by_contra hne
    have hmem : i ∈ (A.nonemptyIndices : Set (Fin m)) := by
      simpa [nonemptyIndices, Finset.nonempty_iff_ne_empty] using hne
    rw [← Finset.range_orderEmbOfFin A.nonemptyIndices rfl] at hmem
    exact hi hmem

/-- Removing empty blocks yields a set composition. -/
theorem removeEmpty_isComposition (A : SetDecomp n m) : A.removeEmpty.IsComposition := by
  intro j
  have hj := Finset.orderEmbOfFin_mem A.nonemptyIndices rfl j
  rw [removeEmpty, blocks_restrictBlocks]
  change (A.blocks ((A.nonemptyIndices.orderEmbOfFin rfl) j)).Nonempty
  simpa [nonemptyIndices] using hj

/-- A two-block set decomposition satisfies `u • ofSubset A = ofSubset B` iff `u(A) = B`. -/
theorem smul_ofSubset_eq_iff (u : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    u • ofSubset A = ofSubset B ↔ A.image u = B := by
  constructor
  · intro h
    have h0 := congrArg (fun D : SetDecomp n 2 ↦ D.blocks 0) h
    simpa using h0
  · intro h
    ext i x
    fin_cases i
    · simp [← h]
    · simp only [Fin.mk_one, blocks_smul, blocks_ofSubset_one, Finset.mem_image,
        Finset.mem_compl]
      constructor
      · rintro ⟨a, ha, rfl⟩ hwb
        have : u a ∈ A.image u := h.symm ▸ hwb
        rcases Finset.mem_image.mp this with ⟨a', ha', hae⟩
        exact ha (u.injective hae ▸ ha')
      · intro hx
        refine ⟨u⁻¹ x, fun hwa ↦ ?_, by simp⟩
        have : x ∈ A.image u := Finset.mem_image.mpr ⟨u⁻¹ x, hwa, by simp⟩
        rw [h] at this
        exact hx this

end SetDecomp

section RowToRowSums

variable (k : Type*) [Semiring k] {n m : ℕ}

/-- The row-to-row sum `∇_{B,A} = ∑_{w ∈ S_n, w(A) = B} w` for set decompositions `A, B`. -/
@[expose]
noncomputable def rowNabla (B A : SetDecomp n m) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ w • A = B),
    MonoidAlgebra.single w (1 : k)

variable {k}

theorem rowNabla_def (B A : SetDecomp n m) :
    rowNabla k B A =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ w • A = B),
        MonoidAlgebra.single w (1 : k) := rfl

@[simp]
theorem coeff_rowNabla (B A : SetDecomp n m) (w : Equiv.Perm (Fin n)) :
    (rowNabla k B A).coeff w = if w • A = B then 1 else 0 := by
  classical
  rw [rowNabla_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp [MonoidAlgebra.coeff_single]
  · intro u _ hu
    simp [MonoidAlgebra.coeff_single, hu]

/-- `∇_{B,A} = 0` unless `|A_i| = |B_i|` for every block `i`. -/
theorem rowNabla_eq_zero_of_exists_card_ne {B A : SetDecomp n m}
    (h : ∃ i : Fin m, (A.blocks i).card ≠ (B.blocks i).card) :
    rowNabla k B A = 0 := by
  ext w
  have hne : w • A ≠ B := by
    intro hw
    rcases h with ⟨i, hi⟩
    have hblk := congrArg (fun D : SetDecomp n m ↦ D.blocks i) hw
    simp only [SetDecomp.blocks_smul] at hblk
    exact hi ((Finset.card_image_of_injective (A.blocks i) w.injective).symm.trans
      (congrArg Finset.card hblk))
  simp [coeff_rowNabla, hne]

/-- Permuting the blocks of both set decompositions by the same `σ ∈ S_m` preserves `∇_{B,A}`. -/
theorem rowNabla_relabelBlocks (B A : SetDecomp n m) (σ : Equiv.Perm (Fin m)) :
    rowNabla k (B.relabelBlocks σ) (A.relabelBlocks σ) = rowNabla k B A := by
  ext w
  have heq : w • A.relabelBlocks σ = B.relabelBlocks σ ↔ w • A = B := by
    simp only [SetDecomp.smul_eq_iff_blocks, SetDecomp.blocks_relabelBlocks]
    exact ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ h (σ i)⟩
  simp only [coeff_rowNabla, heq]

/-- Removing common empty blocks preserves `∇_{B,A}`. -/
theorem rowNabla_restrictBlocks {m' : ℕ} (B A : SetDecomp n m) (e : Fin m' ↪ Fin m)
    (he : ∀ i : Fin m, i ∉ Set.range e → A.blocks i = ∅ ∧ B.blocks i = ∅) :
    rowNabla k (B.restrictBlocks e fun i hi ↦ (he i hi).2)
        (A.restrictBlocks e fun i hi ↦ (he i hi).1) =
      rowNabla k B A := by
  ext w
  simp only [coeff_rowNabla, SetDecomp.smul_eq_iff_blocks, SetDecomp.blocks_restrictBlocks]
  have heq :
      (∀ j : Fin m', (A.blocks (e j)).image w = B.blocks (e j)) ↔
        ∀ i : Fin m, (A.blocks i).image w = B.blocks i := by
    constructor
    · intro h i
      by_cases hi : i ∈ Set.range e
      · rcases hi with ⟨j, rfl⟩
        exact h j
      · rcases he i hi with ⟨hA, hB⟩
        simp [hA, hB]
    · intro h j
      exact h (e j)
  simp [heq]

/-- Padding on the right by empty blocks preserves `∇_{B,A}`. -/
theorem rowNabla_padRight {m' : ℕ} (B A : SetDecomp n m) (hm : m ≤ m') :
    rowNabla k (B.padRight hm) (A.padRight hm) = rowNabla k B A := by
  ext w
  simp only [coeff_rowNabla, SetDecomp.smul_eq_iff_blocks, SetDecomp.blocks_padRight]
  have heq :
      (∀ j : Fin m', (if hj : (j : ℕ) < m then A.blocks ⟨j, hj⟩ else ∅).image w =
          if hj : (j : ℕ) < m then B.blocks ⟨j, hj⟩ else ∅) ↔
        ∀ i : Fin m, (A.blocks i).image w = B.blocks i := by
    constructor
    · intro h i
      have hi := h ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩
      simpa [i.isLt] using hi
    · intro h j
      by_cases hj : (j : ℕ) < m
      · simp [hj, h ⟨j, hj⟩]
      · simp [hj]
  simp [heq]

/-- Row-to-row sums on two-block decompositions `(B, [n] \ B), (A, [n] \ A)` recover `∇_{B,A}`. -/
theorem rowNabla_ofSubset (B A : Finset (Fin n)) :
    rowNabla k (SetDecomp.ofSubset B) (SetDecomp.ofSubset A) = nabla k B A := by
  ext w
  simp [coeff_rowNabla, coeff_nabla, SetDecomp.smul_ofSubset_eq_iff]

/-- Left multiplication of a row-to-row sum by a permutation: `u * ∇_{B,A} = ∇_{u B, A}`. -/
theorem single_mul_rowNabla (u : Equiv.Perm (Fin n)) (B A : SetDecomp n m) :
    MonoidAlgebra.single u (1 : k) * rowNabla k B A = rowNabla k (u • B) A := by
  ext w
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_rowNabla, coeff_rowNabla]
  have heq : (u⁻¹ * w) • A = B ↔ w • A = u • B := by
    rw [mul_smul]
    exact inv_smul_eq_iff
  simp [heq]

/-- Right multiplication of a row-to-row sum by a permutation: `∇_{B,A} * v = ∇_{B, v⁻¹ A}`. -/
theorem rowNabla_mul_single (B A : SetDecomp n m) (v : Equiv.Perm (Fin n)) :
    rowNabla k B A * MonoidAlgebra.single v (1 : k) = rowNabla k B (v⁻¹ • A) := by
  ext w
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, coeff_rowNabla, coeff_rowNabla]
  have heq : (w * v⁻¹) • A = B ↔ w • (v⁻¹ • A) = B := by
    rw [mul_smul]
  simp [heq]

/-- Two-sided permutation action on row-to-row sums: `u * ∇_{B,A} * v = ∇_{u B, v⁻¹ A}`. -/
theorem single_mul_rowNabla_mul_single (u v : Equiv.Perm (Fin n)) (B A : SetDecomp n m) :
    MonoidAlgebra.single u (1 : k) * rowNabla k B A * MonoidAlgebra.single v (1 : k) =
      rowNabla k (u • B) (v⁻¹ • A) := by
  rw [single_mul_rowNabla, rowNabla_mul_single]

end RowToRowSums

section AntipodeRowSums

variable {k : Type*} [CommSemiring k] {n m : ℕ}

/-- `S(∇_{B,A}) = ∇_{A,B}` for row-to-row sums. -/
theorem antipode_rowNabla (B A : SetDecomp n m) :
    antipode k n (rowNabla k B A) = rowNabla k A B := by
  ext w
  rw [coeff_antipode, coeff_rowNabla, coeff_rowNabla]
  have heq : w⁻¹ • A = B ↔ w • B = A := by
    constructor
    · intro h
      calc
        w • B = w • (w⁻¹ • A) := congrArg (w • ·) h.symm
        _ = (w * w⁻¹) • A := (mul_smul w w⁻¹ A).symm
        _ = A := by simp
    · intro h
      calc
        w⁻¹ • A = w⁻¹ • (w • B) := congrArg (w⁻¹ • ·) h.symm
        _ = (w⁻¹ * w) • B := (mul_smul w⁻¹ w B).symm
        _ = B := by simp
  simp [heq]

end AntipodeRowSums

end SetDecompositions

section Antisymmetrizers

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Antisymmetrizers are fixed by the antipode: `S(∇_U^-) = ∇_U^-`. -/
theorem antipode_antisymmetrizerOn (U : Finset (Fin n)) :
    antipode k n (TauCeti.antisymmetrizerOn k U) = TauCeti.antisymmetrizerOn k U := by
  ext w
  rw [coeff_antipode, TauCeti.antisymmetrizerOn_coeff, TauCeti.antisymmetrizerOn_coeff,
    Equiv.Perm.sign_inv]
  have heq : (∀ i ∉ U, w⁻¹ i = i) ↔ (∀ i ∉ U, w i = i) :=
    ⟨fun h i hi ↦ (w.symm_apply_eq.mp (h i hi)).symm,
      fun h i hi ↦ w.symm_apply_eq.mpr (h i hi).symm⟩
  simp only [heq]
  split_ifs <;> rfl

/-- Conjugation by a permutation on an antisymmetzer: `v * ∇_U^- = ∇_{v(U)}^- * v`. -/
theorem single_mul_antisymmetrizerOn (v : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    MonoidAlgebra.single v (1 : k) * TauCeti.antisymmetrizerOn k U =
      TauCeti.antisymmetrizerOn k (U.image v) * MonoidAlgebra.single v (1 : k) := by
  ext w
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_mul_single_apply, mul_one,
    TauCeti.antisymmetrizerOn_coeff, TauCeti.antisymmetrizerOn_coeff]
  have hcond : (∀ i ∉ U, (v⁻¹ * w) i = i) ↔ (∀ j ∉ U.image v, (w * v⁻¹) j = j) := by
    constructor
    · intro h j hj
      have hvj : v⁻¹ j ∉ U := fun hmem ↦ hj (Finset.mem_image.mpr ⟨v⁻¹ j, hmem, by simp⟩)
      simpa using congrArg v (h (v⁻¹ j) hvj)
    · intro h i hi
      have hvi : v i ∉ U.image v := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
        exact hi (v.injective heq ▸ hu)
      simpa using congrArg (v⁻¹ : Equiv.Perm (Fin n)) (h (v i) hvi)
  have hsign : Equiv.Perm.sign (v⁻¹ * w) = Equiv.Perm.sign (w * v⁻¹) := by
    simp [mul_comm]
  simp only [hcond, hsign]
  split_ifs <;> rfl

/-- Removing one point `x ∈ X` factors `∇_X^- = ∇_{X \ {x}}^- * q`. -/
theorem antisymmetrizerOn_eq_erase_mul {X : Finset (Fin n)} {x : Fin n} (hx : x ∈ X) :
    TauCeti.antisymmetrizerOn k X =
      TauCeti.antisymmetrizerOn k (X.erase x) *
        (1 - ∑ y ∈ X.erase x, MonoidAlgebra.single (Equiv.swap y x) (1 : k)) := by
  classical
  ext w
  rw [mul_sub, mul_one, Finset.mul_sum, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one, TauCeti.antisymmetrizerOn_coeff,
    Equiv.Perm.inv_def, Equiv.symm_swap]
  by_cases hX : ∀ i ∉ X, w i = i
  · by_cases hwx : w x = x
    · have hXe : ∀ i ∉ X.erase x, w i = i := fun i hi ↦ by
        by_cases hix : i = x
        · exact hix ▸ hwx
        · exact hX i fun hiX ↦ hi (Finset.mem_erase.mpr ⟨hix, hiX⟩)
      have hsum : (∑ y ∈ X.erase x,
          if ∀ i ∉ X.erase x, (w * Equiv.swap y x) i = i then
            ((Equiv.Perm.sign (w * Equiv.swap y x) : ℤ) : k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
        have hfix := h x (Finset.notMem_erase x X)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at hfix
        exact absurd (w.injective (hfix.trans hwx.symm)) hxy
      split_ifs
      rw [eq_comm, sub_eq_self]
      convert hsum
    · have hinv : w⁻¹ x ∈ X.erase x := by
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hwx ?_, ?_⟩
        · exact (by simpa using congrArg w heq : x = w x).symm
        · by_contra hnot
          have hfx := hX (w⁻¹ x) hnot
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hfx
          exact hwx (by simpa using congrArg w hfx)
      have hXe : ¬ ∀ i ∉ X.erase x, w i = i := fun h ↦ hwx (h x (Finset.notMem_erase x X))
      have hsum : (∑ y ∈ X.erase x,
          if ∀ i ∉ X.erase x, (w * Equiv.swap y x) i = i then
            ((Equiv.Perm.sign (w * Equiv.swap y x) : ℤ) : k) else 0) =
          -((Equiv.Perm.sign w : ℤ) : k) := by
        rw [Finset.sum_eq_single (w⁻¹ x)]
        · have hfix : ∀ i ∉ X.erase x, (w * Equiv.swap (w⁻¹ x) x) i = i := by
            intro i hi
            by_cases hix : i = x
            · subst hix
              simp
            · have hiX : i ∉ X := fun h ↦ hi (Finset.mem_erase.mpr ⟨hix, h⟩)
              have hiinv : i ≠ w⁻¹ x := fun h ↦ by
                subst h
                exact hiX (Finset.erase_subset x X hinv)
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hiinv hix, hX i hiX]
          have hne : w⁻¹ x ≠ x := (Finset.mem_erase.mp hinv).1
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hfix hn), map_mul, Equiv.Perm.sign_swap hne]
          simp
        · intro y _ hne
          refine ite_eq_right_iff.mpr fun h ↦ ?_
          have hfx := h x (Finset.notMem_erase x X)
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at hfx
          exact absurd (w.symm_apply_eq.mpr hfx.symm).symm hne
        · intro hnot
          exact absurd hinv hnot
      split_ifs
      rw [zero_sub, ← neg_inj, neg_neg]
      symm
      convert hsum
  · have hXe : ¬ ∀ i ∉ X.erase x, w i = i := fun h ↦
      hX fun i hi ↦ h i fun hm ↦ hi (Finset.erase_subset x X hm)
    have hsum : (∑ y ∈ X.erase x,
        if ∀ i ∉ X.erase x, (w * Equiv.swap y x) i = i then
          ((Equiv.Perm.sign (w * Equiv.swap y x) : ℤ) : k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      exfalso
      refine hX fun i hi ↦ ?_
      have hix : i ≠ x := fun heq ↦ hi (heq ▸ hx)
      have hiy : i ≠ y := fun heq ↦ hi (heq ▸ Finset.erase_subset x X hy)
      have himem : i ∉ X.erase x := fun hmem ↦ hi (Finset.erase_subset x X hmem)
      simpa [Equiv.swap_apply_of_ne_of_ne hiy hix] using h i himem
    split_ifs
    rw [zero_sub, eq_comm, neg_eq_zero]
    convert hsum

/-- Factor form: if `V ⊆ U`, then `∇_U^- ∈ ∇_V^- * k[S_n]`. -/
theorem antisymmetrizerOn_exists_mul_right {U V : Finset (Fin n)} (hVU : V ⊆ U) :
    ∃ q : MonoidAlgebra k (Equiv.Perm (Fin n)),
      TauCeti.antisymmetrizerOn k U = TauCeti.antisymmetrizerOn k V * q := by
  classical
  have hdiff : ∀ s : Finset (Fin n), ∀ V U : Finset (Fin n),
      V ⊆ U → U \ V = s →
      ∃ q, TauCeti.antisymmetrizerOn k U = TauCeti.antisymmetrizerOn k V * q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro V U hVU hs
      have heq : U = V := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs) hVU
      subst heq
      exact ⟨1, (mul_one _).symm⟩
    | @insert x s hx ih =>
      intro V U hVU hs
      have hxU : x ∈ U := by
        have : x ∈ U \ V := hs ▸ Finset.mem_insert_self x s
        exact (Finset.mem_sdiff.mp this).1
      have hVUe : V ⊆ U.erase x := fun v hv ↦
        Finset.mem_erase.mpr ⟨fun hvx ↦ by
          have : x ∈ U \ V := hs ▸ Finset.mem_insert_self x s
          exact (Finset.mem_sdiff.mp this).2 (hvx ▸ hv), hVU hv⟩
      have hs' : U.erase x \ V = s := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hyx, hyU⟩, hyV⟩
          have hyin : y ∈ insert x s := hs ▸ Finset.mem_sdiff.mpr ⟨hyU, hyV⟩
          exact (Finset.mem_insert.mp hyin).resolve_left hyx
        · intro hys
          have hyin : y ∈ U \ V := hs ▸ Finset.mem_insert_of_mem hys
          rcases Finset.mem_sdiff.mp hyin with ⟨hyU, hyV⟩
          exact ⟨⟨fun hyx ↦ hx (hyx ▸ hys), hyU⟩, hyV⟩
      rcases ih V (U.erase x) hVUe hs' with ⟨q', hq'⟩
      refine ⟨q' * (1 - ∑ y ∈ U.erase x, MonoidAlgebra.single (Equiv.swap y x) (1 : k)), ?_⟩
      rw [antisymmetrizerOn_eq_erase_mul hxU, hq', mul_assoc]
  exact hdiff (U \ V) V U hVU rfl

/-- If `V ⊆ U`, then `∇_U^- * A ⊆ ∇_V^- * A`. -/
theorem antisymmetrizerOn_mul_submodule_mono {U V : Finset (Fin n)} (hVU : V ⊆ U) :
    Submodule.span k {TauCeti.antisymmetrizerOn k U} *
        (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) ≤
      Submodule.span k {TauCeti.antisymmetrizerOn k V} *
        (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  rcases antisymmetrizerOn_exists_mul_right (k := k) hVU with ⟨q, hq⟩
  rw [Submodule.mul_le]
  intro a ha b _
  rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
  rw [smul_mul_assoc, hq, mul_assoc, ← smul_mul_assoc]
  exact Submodule.mul_mem_mul
    (Submodule.smul_mem _ r (Submodule.subset_span rfl)) trivial

end Antisymmetrizers

end Papers.arxiv_2507_22386
