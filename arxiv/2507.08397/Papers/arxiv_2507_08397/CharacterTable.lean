module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bich Van Nguyen, Nguyen Cao Manh Thang,
   "Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant
   Decomposition in Neural Architectures", arXiv:2507.08397, https://arxiv.org/abs/2507.08397.
   Original paper copyright (c) 2025 Bich Van Nguyen and Nguyen Cao Manh Thang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08397.ConjugacyClasses
public import Papers.arxiv_2507_08397.IrreducibleRepresentations

/-!
# Complete Irrep Classification and Character Table of $\mathrm{UT}_3(\mathbb{F}_3)$

This module formalizes Section 3.3.4 (`Paper-AMC2025-nbvan-v6.tex`, lines 871–921) of
Bich Van Nguyen and Nguyen Cao Manh Thang, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its
Applications to Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

Using the character formulas of `ut3OneDimRep` and `ut3ThreeDimRep` / `ut3InducedRep`, we verify
via the Hermitian character pairing that $\rho_1$ and $\rho_2$ are irreducible and pairwise
non-equivalent, assemble the complete $11$-representation family `ut3Irrep : Fin 11 → ...` of
dimensions $(1, \dots, 1, 3, 3)$, prove that every complex irreducible representation of
$\mathrm{UT}_3(\mathbb{F}_3)$ is isomorphic to a unique `ut3Irrep j`, construct the explicit
$11 \times 11$ character table `ut3CharacterTable` matching Table 1, and identify it with
`TauCeti.characterTable`.

## Main declarations

* `hermitianCharPairing_ut3ThreeDimRep_self`, `hermitianCharPairing_ut3InducedRep_self`,
  `isIrreducible_ut3InducedRep_of_ne_zero`, `isIrreducible_ut3ThreeDimRep_of_ne_zero`,
  `isIrreducible_ut3InducedRep_one`, `isIrreducible_ut3InducedRep_two`,
  `isIrreducible_ut3ThreeDimRep_one`, `isIrreducible_ut3ThreeDimRep_two`,
  `isEmpty_equiv_ut3ThreeDimRep_one_two`, `isEmpty_equiv_ut3InducedRep_one_two`: irreducibility
  and pairwise inequivalence of the two degree-$3$ representations $\rho_1, \rho_2$.
* `ut3IrrepDim`, `ut3IrrepDim_def`, `ut3IrrepDim_of_lt_nine`, `ut3IrrepDim_of_nine_le`,
  `ut3Irrep`, `ut3OneDimEquivIrrep`, `ut3ThreeDimEquivIrrep`, `ut3ThreeDimOneEquivIrrepNine`,
  `ut3ThreeDimTwoEquivIrrepTen`, `instIsIrreducibleUt3Irrep`, `pairwise_isEmpty_equiv_ut3Irrep`,
  `existsUnique_ut3Irrep_equiv`: complete $11$-irrep classification of
  $\mathrm{UT}_3(\mathbb{F}_3)$.
* `instInvertibleCardUt3Complex`, `ut3CharacterTable`, `ut3CharacterTable_def`,
  `ut3CharacterTable_apply`, `ut3ClassRep_mem_center_iff`, `ut3CharacterTable_one_dim`,
  `ut3CharacterTable_one_dim_of_lt_three`, `ut3CharacterTable_three_dim`,
  `ut3CharacterTable_nine`, `ut3CharacterTable_ten`,
  `exists_equiv_ut3CharacterTable_eq_characterTable`: explicit $11 \times 11$ character table and
  identification with `TauCeti.characterTable`.

## Source correspondence

* **§3.3.4, Table 1 and Proposition 3.10 (`lines 871–921`)**:
  `hermitianCharPairing_ut3InducedRep_self`, `isIrreducible_ut3InducedRep_of_ne_zero`,
  `isIrreducible_ut3InducedRep_one`, `isIrreducible_ut3InducedRep_two`,
  `isEmpty_equiv_ut3InducedRep_one_two`, `ut3IrrepDim`, `ut3Irrep`, `instIsIrreducibleUt3Irrep`,
  `pairwise_isEmpty_equiv_ut3Irrep`, `existsUnique_ut3Irrep_equiv`, `ut3CharacterTable`,
  `ut3CharacterTable_one_dim`, `ut3CharacterTable_three_dim`, `ut3CharacterTable_nine`,
  `ut3CharacterTable_ten`, `exists_equiv_ut3CharacterTable_eq_characterTable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Subgroup Representation

/-! ### 1. Irreducibility and Pairwise Inequivalence of $\rho_1, \rho_2$ -/

/-- The normalized Hermitian inner product of `(ut3ThreeDimRep k).character` with itself equals `1`
whenever `k ≠ 0`. -/
theorem hermitianCharPairing_ut3ThreeDimRep_self {k : ZMod 3} (hk : k ≠ 0) :
    hermitianCharPairing (ut3ThreeDimRep k).character (ut3ThreeDimRep k).character = 1 := by
  rw [hermitianCharPairing_def, card_ut3_zmod3, ← Equiv.sum_comp ut3EquivProd.symm]
  simp only [ut3EquivProd_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have ha_zero : ∀ a : ZMod 3, a ≠ 0 →
      (∑ b : ZMod 3, ∑ c : ZMod 3,
        (ut3ThreeDimRep k).character (ut3 a b c) *
          (starRingEnd ℂ) ((ut3ThreeDimRep k).character (ut3 a b c))) = 0 := fun a ha ↦
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_right (fun h ↦ ha h.1), zero_mul]
  rw [Finset.sum_eq_single (0 : ZMod 3) (fun a _ ha ↦ ha_zero a ha)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hb_nine : ∀ b : ZMod 3,
      (∑ c : ZMod 3,
        (ut3ThreeDimRep k).character (ut3 0 b c) *
          (starRingEnd ℂ) ((ut3ThreeDimRep k).character (ut3 0 b c))) = 9 := fun b ↦ by
    rw [Finset.sum_eq_single (0 : ZMod 3)]
    · rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_left ⟨rfl, rfl⟩, map_mul, map_ofNat, map_pow]
      have hunit : cubeRootOmega * (starRingEnd ℂ) cubeRootOmega = 1 := by
        rw [conj_cubeRootOmega]
        linear_combination cubeRootOmega_pow_three
      calc 3 * cubeRootOmega ^ (k * b).val * (3 * (starRingEnd ℂ) cubeRootOmega ^ (k * b).val)
          = 9 * (cubeRootOmega * (starRingEnd ℂ) cubeRootOmega) ^ (k * b).val := by
            rw [mul_pow]
            ring
        _ = 9 := by rw [hunit, one_pow, mul_one]
    · intro c _ hc
      rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_right (fun h ↦ hc h.2), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hb_nine]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

/-- The normalized Hermitian inner product of `(ut3InducedRep k).character` with itself equals `1`
whenever `k ≠ 0`. -/
theorem hermitianCharPairing_ut3InducedRep_self {k : ZMod 3} (hk : k ≠ 0) :
    hermitianCharPairing (ut3InducedRep k).character (ut3InducedRep k).character = 1 := by
  rw [Representation.char_iso (ut3InducedEquivThreeDim k)]
  exact hermitianCharPairing_ut3ThreeDimRep_self hk

/-- For every nonzero `k : ZMod 3`, the induced representation `ut3InducedRep k` is irreducible. -/
theorem isIrreducible_ut3InducedRep_of_ne_zero {k : ZMod 3} (hk : k ≠ 0) :
    (ut3InducedRep k).IsIrreducible :=
  (isIrreducible_iff_hermitianCharPairing_self_eq_one (ut3InducedRep k)).mpr
    (hermitianCharPairing_ut3InducedRep_self hk)

/-- For every nonzero `k : ZMod 3`, the coordinate representation `ut3ThreeDimRep k` is
irreducible. -/
theorem isIrreducible_ut3ThreeDimRep_of_ne_zero {k : ZMod 3} (hk : k ≠ 0) :
    (ut3ThreeDimRep k).IsIrreducible :=
  (isIrreducible_iff_hermitianCharPairing_self_eq_one (ut3ThreeDimRep k)).mpr
    (hermitianCharPairing_ut3ThreeDimRep_self hk)

/-- The induced degree-$3$ representation `ut3InducedRep 1` is irreducible. -/
theorem isIrreducible_ut3InducedRep_one : (ut3InducedRep 1).IsIrreducible :=
  isIrreducible_ut3InducedRep_of_ne_zero (by decide)

/-- The induced degree-$3$ representation `ut3InducedRep 2` is irreducible. -/
theorem isIrreducible_ut3InducedRep_two : (ut3InducedRep 2).IsIrreducible :=
  isIrreducible_ut3InducedRep_of_ne_zero (by decide)

/-- The coordinate degree-$3$ representation `ut3ThreeDimRep 1` is irreducible. -/
theorem isIrreducible_ut3ThreeDimRep_one : (ut3ThreeDimRep 1).IsIrreducible :=
  isIrreducible_ut3ThreeDimRep_of_ne_zero (by decide)

/-- The coordinate degree-$3$ representation `ut3ThreeDimRep 2` is irreducible. -/
theorem isIrreducible_ut3ThreeDimRep_two : (ut3ThreeDimRep 2).IsIrreducible :=
  isIrreducible_ut3ThreeDimRep_of_ne_zero (by decide)

/-- The two degree-$3$ coordinate representations `ut3ThreeDimRep 1` and `ut3ThreeDimRep 2` are
non-equivalent. -/
theorem isEmpty_equiv_ut3ThreeDimRep_one_two :
    IsEmpty ((ut3ThreeDimRep 1).Equiv (ut3ThreeDimRep 2)) := by
  refine ⟨fun e ↦ ?_⟩
  have h010 := congrFun (Representation.char_iso e) (ut3 0 1 0)
  rw [character_ut3ThreeDimRep_ut3 (by decide), character_ut3ThreeDimRep_ut3 (by decide),
    ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩] at h010
  have hval1 : ((1 : ZMod 3) * 1).val = 1 := rfl
  have hval2 : ((2 : ZMod 3) * 1).val = 2 := rfl
  rw [hval1, hval2, pow_one] at h010
  have hω : cubeRootOmega = cubeRootOmega ^ 2 :=
    mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h010
  have hne0 : cubeRootOmega ≠ 0 := isPrimitiveRoot_cubeRootOmega.ne_zero (by decide)
  exact cubeRootOmega_ne_one (mul_left_cancel₀ hne0 (by linear_combination hω.symm))

/-- The two degree-$3$ induced representations `ut3InducedRep 1` and `ut3InducedRep 2` are
non-equivalent. -/
theorem isEmpty_equiv_ut3InducedRep_one_two :
    IsEmpty ((ut3InducedRep 1).Equiv (ut3InducedRep 2)) :=
  ⟨fun e ↦ isEmpty_equiv_ut3ThreeDimRep_one_two.false
    ((ut3InducedEquivThreeDim 1).symm.trans (e.trans (ut3InducedEquivThreeDim 2)))⟩

/-! ### 2. Complete $11$-Irrep Family and Classification -/

/-- Dimensions `(1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3)` of the $11$ irreducible complex representations
of $\mathrm{UT}_3(\mathbb{F}_3)$. -/
@[nolint defsWithUnderscore]
def ut3IrrepDim : Fin 11 → ℕ := fun j ↦ if j.val < 9 then 1 else 3

/-- Defining formula for `ut3IrrepDim`. -/
theorem ut3IrrepDim_def (j : Fin 11) : ut3IrrepDim j = if j.val < 9 then 1 else 3 := (rfl)

@[simp, grind =]
theorem ut3IrrepDim_of_lt_nine {j : Fin 11} (hj : j.val < 9) : ut3IrrepDim j = 1 := ite_eq_left hj

@[simp, grind =]
theorem ut3IrrepDim_of_nine_le {j : Fin 11} (hj : 9 ≤ j.val) : ut3IrrepDim j = 3 :=
  ite_eq_right (Nat.not_lt.mpr hj)

/-- Canonical bijection between `ZMod 3` and `Fin 3` via `ZMod.val`. -/
@[nolint defsWithUnderscore]
def zmod3EquivFin3 : ZMod 3 ≃ Fin 3 where
  toFun n := ⟨n.val, n.val_lt⟩
  invFun i := (i.val : ZMod 3)
  left_inv n := ZMod.natCast_zmod_val n
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Transport a representation `ρ : Representation k G V` across a `k`-linear equivalence
`e : V ≃ₗ[k] W`. -/
@[nolint defsWithUnderscore]
def transportRep {k G V W : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρ : Representation k G V) (e : V ≃ₗ[k] W) : Representation k G W where
  toFun g := (e : V →ₗ[k] W) ∘ₗ ρ g ∘ₗ (e.symm : W →ₗ[k] V)
  map_one' := LinearMap.ext fun w ↦ by simp
  map_mul' g h := LinearMap.ext fun w ↦ by simp

/-- Equivariant equivalence `ρ.Equiv (transportRep ρ e)` induced by `e : V ≃ₗ[k] W`. -/
@[nolint defsWithUnderscore]
def transportRepEquiv {k G V W : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρ : Representation k G V) (e : V ≃ₗ[k] W) : ρ.Equiv (transportRep ρ e) :=
  Representation.Equiv.mk e fun g ↦ LinearMap.ext fun v ↦ by simp [transportRep]

/-- Complete indexed family of the $11$ complex irreducible representations of
$\mathrm{UT}_3(\mathbb{F}_3)$ on `Fin (ut3IrrepDim j) → ℂ`: indices `0..8` carry
$\rho_{\lfloor j/3 \rfloor, j \bmod 3}$ on `Fin 1 → ℂ`, index `9` carries $\rho_1$ on `Fin 3 → ℂ`,
and index `10` carries $\rho_2$ on `Fin 3 → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3Irrep (j : Fin 11) :
    Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
      (Fin (ut3IrrepDim j) → ℂ) :=
  if hj : j.val < 9 then
    transportRep (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3) ((j.val % 3 : ℕ) : ZMod 3))
      ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans
        (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (ut3IrrepDim_of_lt_nine hj))))
  else
    transportRep (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3))
      ((LinearEquiv.funCongrLeft ℂ ℂ zmod3EquivFin3.symm).trans
        (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (ut3IrrepDim_of_nine_le (Nat.le_of_not_lt hj)))))

/-- For `j.val < 9`, `ut3Irrep j` is equivariantly isomorphic to
`ut3OneDimRep (j.val / 3) (j.val % 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3OneDimEquivIrrep {j : Fin 11} (hj : j.val < 9) :
    (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3) ((j.val % 3 : ℕ) : ZMod 3)).Equiv (ut3Irrep j) :=
  let e := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (ut3IrrepDim_of_lt_nine hj)))
  Representation.Equiv.mk e fun g ↦ by
    dsimp only [ut3Irrep]
    rw [dite_eq_left hj]
    exact (transportRepEquiv _ e).isIntertwining' g

@[simp, grind =]
theorem ut3OneDimEquivIrrep_apply {j : Fin 11} (hj : j.val < 9) (z : ℂ)
    (q : Fin (ut3IrrepDim j)) : ut3OneDimEquivIrrep hj z q = z := (rfl)

@[simp, grind =]
theorem ut3OneDimEquivIrrep_symm_apply {j : Fin 11} (hj : j.val < 9)
    (v : Fin (ut3IrrepDim j) → ℂ) :
    (ut3OneDimEquivIrrep hj).symm v = v ⟨0, by simp [ut3IrrepDim_of_lt_nine hj]⟩ := (rfl)

/-- Explicit action of `ut3Irrep j` for one-dimensional indices `j.val < 9`. -/
theorem ut3Irrep_apply_of_lt_nine {j : Fin 11} (hj : j.val < 9)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (v : Fin (ut3IrrepDim j) → ℂ) (q : Fin (ut3IrrepDim j)) :
    ut3Irrep j g v q =
      cubeRootOmega ^
        (((j.val / 3 : ℕ) : ZMod 3) * ut3CoordA g + ((j.val % 3 : ℕ) : ZMod 3) * ut3CoordC g).val *
        v q := by
  have hdim : ut3IrrepDim j = 1 := ut3IrrepDim_of_lt_nine hj
  have hq : q = ⟨0, by simp [hdim]⟩ := Fin.ext (by
    have := q.isLt
    omega)
  have he := congrFun
    (LinearMap.congr_fun ((ut3OneDimEquivIrrep hj).isIntertwining' g)
      ((ut3OneDimEquivIrrep hj).symm v)) q
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at he
  rw [(ut3OneDimEquivIrrep hj).apply_symm_apply, ut3OneDimEquivIrrep_apply,
    ut3OneDimRep_apply, ut3OneDimEquivIrrep_symm_apply] at he
  rw [← he, hq]

/-- For `9 ≤ j.val`, `ut3Irrep j` is equivariantly isomorphic to
`ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ThreeDimEquivIrrep {j : Fin 11} (hj : 9 ≤ j.val) :
    (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)).Equiv (ut3Irrep j) :=
  let e := (LinearEquiv.funCongrLeft ℂ ℂ zmod3EquivFin3.symm).trans
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (ut3IrrepDim_of_nine_le hj)))
  Representation.Equiv.mk e fun g ↦ by
    dsimp only [ut3Irrep]
    rw [dite_eq_right (Nat.not_lt.mpr hj)]
    exact (transportRepEquiv _ e).isIntertwining' g

@[simp, grind =]
theorem ut3ThreeDimEquivIrrep_apply {j : Fin 11} (hj : 9 ≤ j.val) (v : ZMod 3 → ℂ)
    (q : Fin (ut3IrrepDim j)) : ut3ThreeDimEquivIrrep hj v q = v (q.val : ZMod 3) := (rfl)

@[simp, grind =]
theorem ut3ThreeDimEquivIrrep_symm_apply {j : Fin 11} (hj : 9 ≤ j.val)
    (v : Fin (ut3IrrepDim j) → ℂ) (n : ZMod 3) :
    (ut3ThreeDimEquivIrrep hj).symm v n =
      v ⟨n.val, Nat.lt_of_lt_of_eq n.val_lt (ut3IrrepDim_of_nine_le hj).symm⟩ := (rfl)

/-- Explicit action of `ut3Irrep j` for three-dimensional indices `9 ≤ j.val`. -/
theorem ut3Irrep_apply_of_nine_le {j : Fin 11} (hj : 9 ≤ j.val)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (v : Fin (ut3IrrepDim j) → ℂ) (q : Fin (ut3IrrepDim j)) :
    ut3Irrep j g v q =
      cubeRootOmega ^
        (((j.val - 8 : ℕ) : ZMod 3) * (ut3CoordB g + (q.val : ZMod 3) * ut3CoordC g)).val *
        v ⟨(ut3CoordA g + (q.val : ZMod 3)).val,
          Nat.lt_of_lt_of_eq (ZMod.val_lt _) (ut3IrrepDim_of_nine_le hj).symm⟩ := by
  have he := congrFun
    (LinearMap.congr_fun ((ut3ThreeDimEquivIrrep hj).isIntertwining' g)
      ((ut3ThreeDimEquivIrrep hj).symm v)) q
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at he
  rw [(ut3ThreeDimEquivIrrep hj).apply_symm_apply, ut3ThreeDimEquivIrrep_apply,
    ut3ThreeDimRep_apply, ut3ThreeDimEquivIrrep_symm_apply] at he
  exact he.symm

/-- `ut3Irrep 9` is equivariantly isomorphic to `ut3ThreeDimRep 1`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ThreeDimOneEquivIrrepNine : (ut3ThreeDimRep 1).Equiv (ut3Irrep 9) :=
  ut3ThreeDimEquivIrrep (j := 9) (by decide)

/-- `ut3Irrep 10` is equivariantly isomorphic to `ut3ThreeDimRep 2`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ThreeDimTwoEquivIrrepTen : (ut3ThreeDimRep 2).Equiv (ut3Irrep 10) :=
  ut3ThreeDimEquivIrrep (j := 10) (by decide)

/-- Every member `ut3Irrep j` of the $11$-representation family is irreducible. -/
scoped instance instIsIrreducibleUt3Irrep (j : Fin 11) :
    (ut3Irrep j).IsIrreducible := by
  by_cases hj : j.val < 9
  · let e := ut3OneDimEquivIrrep hj
    exact Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v) inferInstance
  · have hj9 : 9 ≤ j.val := Nat.le_of_not_lt hj
    have hk : ((j.val - 8 : ℕ) : ZMod 3) ≠ 0 :=
      (by decide : ∀ m : Fin 11, 9 ≤ m.val → ((m.val - 8 : ℕ) : ZMod 3) ≠ 0) j hj9
    let e := ut3ThreeDimEquivIrrep hj9
    exact Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v)
      (isIrreducible_ut3ThreeDimRep_of_ne_zero hk)

private lemma div_mod_three_ne_of_lt_nine :
    ∀ {i j : Fin 11}, i.val < 9 → j.val < 9 → i ≠ j →
      (((i.val / 3 : ℕ) : ZMod 3), ((i.val % 3 : ℕ) : ZMod 3)) ≠
        (((j.val / 3 : ℕ) : ZMod 3), ((j.val % 3 : ℕ) : ZMod 3)) := by decide

/-- Distinct indices in `Fin 11` yield non-equivalent irreducible representations of
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem pairwise_isEmpty_equiv_ut3Irrep :
    Pairwise fun i j : Fin 11 ↦ IsEmpty ((ut3Irrep i).Equiv (ut3Irrep j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  by_cases hi : i.val < 9
  · by_cases hj : j.val < 9
    · exact (isEmpty_equiv_ut3OneDimRep_of_ne (div_mod_three_ne_of_lt_nine hi hj hij)).false
        ((ut3OneDimEquivIrrep hi).trans (e.trans (ut3OneDimEquivIrrep hj).symm))
    · have hfin := e.toLinearEquiv.finrank_eq
      simp only [Module.finrank_fin_fun, ut3IrrepDim_of_lt_nine hi,
        ut3IrrepDim_of_nine_le (Nat.le_of_not_lt hj)] at hfin
      omega
  · by_cases hj : j.val < 9
    · have hfin := e.toLinearEquiv.finrank_eq
      simp only [Module.finrank_fin_fun, ut3IrrepDim_of_nine_le (Nat.le_of_not_lt hi),
        ut3IrrepDim_of_lt_nine hj] at hfin
      omega
    · have hi9 : 9 ≤ i.val := Nat.le_of_not_lt hi
      have hj9 : 9 ≤ j.val := Nat.le_of_not_lt hj
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      have hcases : i = 9 ∧ j = 10 ∨ i = 10 ∧ j = 9 := by
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        rcases (by omega : i.val = 9 ∨ i.val = 10) with hi' | hi' <;>
          rcases (by omega : j.val = 9 ∨ j.val = 10) with hj' | hj'
        · exact absurd (hi'.trans hj'.symm) hne
        · exact Or.inl ⟨Fin.ext hi', Fin.ext hj'⟩
        · exact Or.inr ⟨Fin.ext hi', Fin.ext hj'⟩
        · exact absurd (hi'.trans hj'.symm) hne
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isEmpty_equiv_ut3ThreeDimRep_one_two.false
          (ut3ThreeDimOneEquivIrrepNine.trans (e.trans ut3ThreeDimTwoEquivIrrepTen.symm))
      · exact isEmpty_equiv_ut3ThreeDimRep_one_two.false
          (ut3ThreeDimOneEquivIrrepNine.trans (e.symm.trans ut3ThreeDimTwoEquivIrrepTen.symm))

/-- Scoped `Invertible` instance for `(Nat.card (UT_3(𝔽_3)) : ℂ) = 27`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instInvertibleCardUt3Complex :
    Invertible (Nat.card (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) : ℂ) :=
  invertibleOfNonzero (by
    rw [card_ut3_zmod3]
    norm_num)

/-- **Completeness of the irreducible representations of $\mathrm{UT}_3(\mathbb{F}_3)$**: every
complex irreducible representation of $\mathrm{UT}_3(\mathbb{F}_3)$ is equivariantly isomorphic to
`ut3Irrep j` for a unique index `j : Fin 11`. -/
theorem existsUnique_ut3Irrep_equiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) V)
    [σ.IsIrreducible] :
    ∃! j : Fin 11, Nonempty (σ.Equiv (ut3Irrep j)) := by
  have hcard : Nat.card (Fin 11) =
      Nat.card (ConjClasses (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) := by
    rw [Nat.card_fin, card_conjClasses_ut3_zmod3]
  obtain ⟨j, hj⟩ :=
    TauCeti.ClassFunction.exists_nonempty_equiv ut3Irrep pairwise_isEmpty_equiv_ut3Irrep hcard σ
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact (pairwise_isEmpty_equiv_ut3Irrep hne).false (hj'.some.symm.trans hj.some)

/-! ### 3. Explicit $11 \times 11$ Character Table -/

/-- The $11 \times 11$ character table of $\mathrm{UT}_3(\mathbb{F}_3)$, where row `i` corresponds
to the conjugacy-class representative `ut3ClassRep i` ($C_{i+1}$) and column `j` to `ut3Irrep j`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3CharacterTable : Matrix (Fin 11) (Fin 11) ℂ :=
  fun i j ↦ (ut3Irrep j).character (ut3ClassRep i)

/-- Defining formula for `ut3CharacterTable`. -/
theorem ut3CharacterTable_def :
    ut3CharacterTable = fun i j ↦ (ut3Irrep j).character (ut3ClassRep i) := (rfl)

@[simp, grind =]
theorem ut3CharacterTable_apply (i j : Fin 11) :
    ut3CharacterTable i j = (ut3Irrep j).character (ut3ClassRep i) := (rfl)

/-- A conjugacy-class representative `ut3ClassRep i` lies in the center of
$\mathrm{UT}_3(\mathbb{F}_3)$ if and only if `i.val < 3` (the three singleton classes
$C_1, C_2, C_3$). -/
theorem ut3ClassRep_mem_center_iff (i : Fin 11) :
    ut3ClassRep i ∈ Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ↔
      i.val < 3 := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  fin_cases i <;> simp [h20, mem_center_ut3_zmod3_iff]

/-- Entry formula for the nine one-dimensional columns (`j.val < 9`) of `ut3CharacterTable`. -/
theorem ut3CharacterTable_one_dim (i : Fin 11) {j : Fin 11} (hj : j.val < 9) :
    ut3CharacterTable i j =
      cubeRootOmega ^
        (((j.val / 3 : ℕ) : ZMod 3) * ut3CoordA (ut3ClassRep i) +
          ((j.val % 3 : ℕ) : ZMod 3) * ut3CoordC (ut3ClassRep i)).val := by
  rw [ut3CharacterTable_apply, ← Representation.char_iso (ut3OneDimEquivIrrep hj),
    character_ut3OneDimRep]

/-- On the three central classes (`i.val < 3`), every one-dimensional column (`j.val < 9`) of
`ut3CharacterTable` takes value `1`. -/
theorem ut3CharacterTable_one_dim_of_lt_three {i j : Fin 11} (hi : i.val < 3) (hj : j.val < 9) :
    ut3CharacterTable i j = 1 := by
  obtain ⟨ha, hc⟩ :=
    (mem_center_ut3_zmod3_iff (ut3ClassRep i)).mp ((ut3ClassRep_mem_center_iff i).mpr hi)
  rw [ut3CharacterTable_one_dim i hj, ha, hc, mul_zero, mul_zero, add_zero, ZMod.val_zero, pow_zero]

/-- Explicit per-row entry formula for the two three-dimensional columns (`9 ≤ j.val`) of
`ut3CharacterTable`: entries equal `3` at row `0` ($I_3$), `3 * ω^k` at row `1` ($g(0, 1, 0)$),
`3 * ω^{2 k}` at row `2` ($g(0, 2, 0)$), and `0` on rows `3..10` ($C_4, \dots, C_{11}$), where
`k = ((j.val - 8 : ℕ) : ZMod 3)`. -/
theorem ut3CharacterTable_three_dim (i : Fin 11) {j : Fin 11} (hj : 9 ≤ j.val) :
    ut3CharacterTable i j =
      if i = 0 then 3
      else if i = 1 then 3 * cubeRootOmega ^ (((j.val - 8 : ℕ) : ZMod 3)).val
      else if i = 2 then 3 * cubeRootOmega ^ (2 * ((j.val - 8 : ℕ) : ZMod 3)).val
      else 0 := by
  have hk : ((j.val - 8 : ℕ) : ZMod 3) ≠ 0 :=
    (by decide : ∀ m : Fin 11, 9 ≤ m.val → ((m.val - 8 : ℕ) : ZMod 3) ≠ 0) j hj
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  rw [ut3CharacterTable_apply, ← Representation.char_iso (ut3ThreeDimEquivIrrep hj)]
  fin_cases i <;> simp [← ut3_zero, character_ut3ThreeDimRep_ut3 hk, mul_comm, h20]

/-- Explicit per-row values for column `9` ($\chi_{\rho_1}$) of `ut3CharacterTable`. -/
theorem ut3CharacterTable_nine (i : Fin 11) :
    ut3CharacterTable i 9 =
      if i = 0 then 3
      else if i = 1 then 3 * cubeRootOmega
      else if i = 2 then 3 * cubeRootOmega ^ 2
      else 0 := by
  have h1 : (((9 : Fin 11).val - 8 : ℕ) : ZMod 3).val = 1 := rfl
  have h2 : (2 * (((9 : Fin 11).val - 8 : ℕ) : ZMod 3)).val = 2 := rfl
  rw [ut3CharacterTable_three_dim i (j := 9) (by decide), h1, h2, pow_one]

/-- Explicit per-row values for column `10` ($\chi_{\rho_2}$) of `ut3CharacterTable`. -/
theorem ut3CharacterTable_ten (i : Fin 11) :
    ut3CharacterTable i 10 =
      if i = 0 then 3
      else if i = 1 then 3 * cubeRootOmega ^ 2
      else if i = 2 then 3 * cubeRootOmega
      else 0 := by
  have h1 : (((10 : Fin 11).val - 8 : ℕ) : ZMod 3).val = 2 := rfl
  have h2 : (2 * (((10 : Fin 11).val - 8 : ℕ) : ZMod 3)).val = 1 := rfl
  rw [ut3CharacterTable_three_dim i (j := 10) (by decide), h1, h2, pow_one]

/-- Up to the unique bijection matching `ut3Irrep` to the enumerated irreducible characters in
`TauCeti.characterTable` and `ut3ConjClassesEquiv` on conjugacy classes, `ut3CharacterTable` is the
transpose-indexed complex character table of $\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem exists_equiv_ut3CharacterTable_eq_characterTable :
    ∃ σ : Fin 11 ≃
        Fin (Nat.card (ConjClasses (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)))),
      ∀ (i j : Fin 11),
        ut3CharacterTable i j =
          TauCeti.characterTable ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
            (σ j) (ut3ConjClassesEquiv i) := by
  choose f hf using fun j : Fin 11 ↦
    TauCeti.exists_irreducibleCharacter_eq ℂ
      (TauCeti.character_mem_irreducibleCharacters (ut3Irrep j))
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfj
    by_contra hne
    have hchar : (ut3Irrep j₁).character = (ut3Irrep j₂).character :=
      (hf j₁).symm.trans ((congrArg (TauCeti.irreducibleCharacter ℂ) hfj).trans (hf j₂))
    have h0 := hermitianCharPairing_character_eq_zero_of_isEmpty_equiv
      (pairwise_isEmpty_equiv_ut3Irrep hne)
    have h1 := (isIrreducible_iff_hermitianCharPairing_self_eq_one
      (ut3Irrep j₁)).mp inferInstance
    conv at h1 =>
      lhs
      arg 2
      rw [hchar]
    exact one_ne_zero (h1.symm.trans h0)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_fin, card_conjClasses_ut3_zmod3]⟩
  refine ⟨Equiv.ofBijective f hbij, fun i j ↦ ?_⟩
  rw [ut3CharacterTable_apply, ut3ConjClassesEquiv_apply, TauCeti.characterTable_apply,
    Equiv.ofBijective_apply, hf j]

end Papers.arxiv_2507_08397
