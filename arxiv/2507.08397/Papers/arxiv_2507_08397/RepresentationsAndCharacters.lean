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

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Pi.Basic

import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Induction.Character

/-!
# Group Representations, Character Theory, and Induced Representations

This module formalizes Sections 2.1–2.3 (`Paper-AMC2025-nbvan-v6.tex`,
lines 134–315) of Bich Van Nguyen and Nguyen Cao Manh Thang, *"Representation Theory of
$UT_3(\mathbb{F}_3)$ and its Applications to Equivariant Decomposition in Neural Architectures"*
(`arXiv:2507.08397v1`).

## Main declarations

* **Group actions, Schur's lemma, direct sums, and Maschke's theorem (§2.1)**:
  * `IsActionInvariant`, `isActionInvariant_def`, `isActionInvariant_iff`: group-action invariance
    of a map `φ : X → Y` (with equivariant maps modeled by Mathlib's `MulActionHom` `X →[G] Y`).
  * `intertwiningMap_eq_zero_of_isEmpty_equiv` and `exists_eq_smul_id_of_isIrreducible`: Schur's
    lemma for inequivalent irreducible representations and for endomorphisms of finite-dimensional
    irreducible representations over an algebraically closed field.
  * `directSumPow`, `directSumPow_def`, `directSumPow_apply`: multiplicity-indexed direct sum
    `∀ i : ι, Fin (m i) → V i` of a family of representations `μ : ∀ i, Representation k G (V i)`.
  * `isSemisimpleRepresentation_of_charZero`, `exists_equiv_pi_irreducible`, and
    `exists_invertible_matrix_blockDiagonal`: Maschke's theorem in characteristic zero (covering
    both `ℝ` and `ℂ`), decomposition into a finite product of irreducible subrepresentations, and
    simultaneous matrix block-diagonalization `P⁻¹ ρ(g) P`.
* **Character theory and Hermitian character pairing (§2.2)**:
  * `character_one_complex`, `character_inv_complex`, `character_conj_complex`: evaluation at `1`,
    complex conjugation at `g⁻¹`, and conjugation invariance for complex representations of finite
    groups.
  * `character_prod_apply`, `character_pi`, `character_directSumPow`: additivity of characters on
    binary products, finite products, and multiplicity-indexed direct sums.
  * `hermitianCharPairing`, `hermitianCharPairing_def`,
    `hermitianCharPairing_character_eq_characterPairing`: normalized Hermitian pairing of complex
    functions on a finite group and its identification on characters with
    `TauCeti.ClassFunction.characterPairing`.
  * `hermitianCharPairing_character_eq_zero_of_isEmpty_equiv`,
    `isIrreducible_iff_hermitianCharPairing_self_eq_one`,
    `hermitianCharPairing_directSumPow_eq_multiplicity`, and
    `card_irreducibleCharacters_complex_eq_card_conjClasses`: character orthonormality,
    irreducibility criterion, multiplicity extraction, and equality between the number of complex
    irreducible characters and the number of conjugacy classes.
* **Coinduced / induced representations and character formulas (§2.3)**:
  * `coindVEquivRightCosetFun`, `coindVEquivRightCosetFun_def`, `coindVEquivRightCosetFun_apply`,
    `coindVEquivRightCosetFun_symm_apply`, `instFiniteDimensionalCoindV`, `finrank_coindV`:
    right-coset determination of `Representation.coindV H.subtype θ` and the index-times-degree
    dimension formula.
  * `character_coind_eq_character_ind`, `character_coind_eq_character_indFDRep`,
    `character_coind_eq_sum_quotient`, `character_coind_eq_sum_transversal`,
    `character_coind_eq_card_inv_mul_sum`, `character_coind_one_ne_sum_of_one_lt_card`, and
    `character_coind_ne_unnormalized_sum_perm_fin_three`: induced character formulas summed over
    left-coset transversals and (normalized by `|H|⁻¹`) over `G`, together with counterexamples
    showing the necessity of the `|H|⁻¹` factor.

## Source correspondence

* **§2.1 (`Paper-AMC2025-nbvan-v6.tex`, lines 134–226)**:
  * Definitions 2.1–2.3, Remark 2.4, Definition 2.5, & Definitions 2.7–2.8 (eq. `(2.1)`): modeled by
    `MulAction`, `IsActionInvariant`, `MulActionHom`, `Representation`, `Representation.asModule`,
    `Representation.IntertwiningMap`, `Representation.Equiv`, `Subrepresentation`,
    `Representation.IsIrreducible`, `Representation.prod`, `Representation.pi`, and
    `directSumPow`.
  * Lemma 2.6: `intertwiningMap_eq_zero_of_isEmpty_equiv`,
    `exists_eq_smul_id_of_isIrreducible`.
  * Definition 2.9 (eq. `(2.2)`) & Theorem 2.10:
    `isSemisimpleRepresentation_of_charZero`, `exists_equiv_pi_irreducible`,
    `exists_invertible_matrix_blockDiagonal`.
* **§2.2 (`Paper-AMC2025-nbvan-v6.tex`, lines 227–293)**:
  * Definition 2.11, Proposition 2.12, eq. `(2.3)`, &
    Definition 2.13 (eq. `(2.4)`): `Representation.character`, `character_one_complex`,
    `character_inv_complex`, `character_conj_complex`, `character_prod_apply`, `character_pi`,
    `character_directSumPow`, `hermitianCharPairing`,
    `hermitianCharPairing_character_eq_characterPairing`.
  * Theorems 2.14, 2.15 (eqs. `(2.5)`–`(2.7)`), Definition 2.16,
    & Theorem 2.17: `hermitianCharPairing_character_eq_zero_of_isEmpty_equiv`,
    `isIrreducible_iff_hermitianCharPairing_self_eq_one`,
    `hermitianCharPairing_directSumPow_eq_multiplicity`, `IsConj`, `ConjClasses`,
    `card_irreducibleCharacters_complex_eq_card_conjClasses`.
* **§2.3 (`Paper-AMC2025-nbvan-v6.tex`, lines 294–315)**:
  * Definition 2.18 & Remark 2.19: `Representation.coind H.subtype θ`,
    `coindVEquivRightCosetFun`, `instFiniteDimensionalCoindV`, `finrank_coindV`.
  * Theorem 2.20 (eq. `(2.8)`): `character_coind_eq_character_ind`,
    `character_coind_eq_character_indFDRep`, `character_coind_eq_sum_quotient`,
    `character_coind_eq_sum_transversal`, `character_coind_eq_card_inv_mul_sum`.

## Formalization Notes

* **Missing normalization factor in Theorem 2.20, eq. `(2.8)` (`Paper-AMC2025-nbvan-v6.tex`,
  line 312)**:
  The transversal sum $\chi_{\mathrm{Ind}_H^G(\theta)}(u) = \sum_{r \in R,\, r^{-1} u r \in H}
  \chi_\theta(r^{-1} u r)$ holds as stated (`character_coind_eq_sum_transversal`), whereas the
  second equality omits $|H|^{-1}$ when reindexing from left coset representatives $r \in R$ to all
  $s \in G$. The sharp whole-group formula carries $(|H| : \mathbb{C})^{-1}$
  (`character_coind_eq_card_inv_mul_sum`), while the unnormalized sum disagrees with the character
  at `1` whenever $|H| > 1$ and $\dim W > 0$ (`character_coind_one_ne_sum_of_one_lt_card`,
  `character_coind_ne_unnormalized_sum_perm_fin_three`).
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Representation

/-! ### 1. Group Actions, Schur's Lemma, Direct Sums, and Maschke's Theorem -/

section GroupActions

/-- A map `φ : X → Y` is invariant under an action of `G` on `X` if `φ (g • x) = φ x` for all
`g : G` and `x : X`. -/
@[nolint defsWithUnderscore]
def IsActionInvariant (G : Type*) {X Y : Type*} [SMul G X] (φ : X → Y) : Prop :=
  ∀ (g : G) (x : X), φ (g • x) = φ x

/-- Defining formula for `IsActionInvariant`. -/
theorem isActionInvariant_def (G : Type*) {X Y : Type*} [SMul G X] (φ : X → Y) :
    IsActionInvariant G φ = ∀ (g : G) (x : X), φ (g • x) = φ x := (rfl)

@[simp, grind =]
theorem isActionInvariant_iff {G X Y : Type*} [SMul G X] {φ : X → Y} :
    IsActionInvariant G φ ↔ ∀ (g : G) (x : X), φ (g • x) = φ x := Iff.rfl

end GroupActions

section Schur

/-- **Schur's lemma for inequivalent irreducible representations**: any intertwining map between
two non-equivalent irreducible representations of a group over a field is zero. -/
theorem intertwiningMap_eq_zero_of_isEmpty_equiv {k G V₁ V₂ : Type*} [Field k] [Group G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] (h : IsEmpty (ρ₁.Equiv ρ₂))
    (T : IntertwiningMap ρ₁ ρ₂) : T = 0 := by
  have : IsEmpty (ρ₁.Equiv ρ₂) := h
  exact Subsingleton.elim T 0

/-- **Schur's lemma for equivariant endomorphisms**: over an algebraically closed field, every
intertwining endomorphism of a finite-dimensional irreducible representation of a group is a scalar
multiple of the identity linear map. -/
theorem exists_eq_smul_id_of_isIrreducible {k G V : Type*} [Field k] [IsAlgClosed k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} [ρ.IsIrreducible] (T : IntertwiningMap ρ ρ) :
    ∃ c : k, T.toLinearMap = c • LinearMap.id := by
  obtain ⟨c, hc⟩ :=
    IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) T.toLinearMap T.isIntertwining
  exact ⟨c, LinearMap.ext fun v ↦ (hc v).trans (by simp)⟩

end Schur

section DirectSumPow

variable {k G ι : Type*} [Semiring k] [Monoid G] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]

/-- Multiplicity-indexed direct sum `⨁ i, (V i)^(⊕ m i)` of a family of representations `μ i`,
modeled on the product carrier `∀ i : ι, Fin (m i) → V i` with componentwise action. -/
@[nolint defsWithUnderscore]
noncomputable def directSumPow (μ : ∀ i, Representation k G (V i)) (m : ι → ℕ) :
    Representation k G (∀ i : ι, Fin (m i) → V i) :=
  Representation.pi fun i ↦ Representation.pi fun _ ↦ μ i

/-- Defining formula for `directSumPow` in terms of `Representation.pi`. -/
theorem directSumPow_def (μ : ∀ i, Representation k G (V i)) (m : ι → ℕ) :
    directSumPow μ m = Representation.pi fun i ↦ Representation.pi fun _ ↦ μ i := (rfl)

@[simp, grind =]
theorem directSumPow_apply (μ : ∀ i, Representation k G (V i)) (m : ι → ℕ)
    (g : G) (x : ∀ i : ι, Fin (m i) → V i) (i : ι) (j : Fin (m i)) :
    directSumPow μ m g x i j = μ i g (x i j) := by
  rw [directSumPow_def, pi_apply, pi_apply]

end DirectSumPow

section Maschke

/-- Push a subrepresentation of `U.toRepresentation` forward along the ambient inclusion
`U.toSubmodule.subtype` to a subrepresentation of `ρ`. -/
private def liftSubrepresentation {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] {ρ : Representation k G V}
    (U : Subrepresentation ρ) (S : Subrepresentation U.toRepresentation) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmodule.map U.toSubmodule.subtype
  apply_mem_toSubmodule g := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨U.toRepresentation g u, S.apply_mem_toSubmodule g hu, rfl⟩

/-- Pushing a subrepresentation `S` of `U.toRepresentation` into the ambient representation `ρ`
yields an equivalent representation. -/
private noncomputable def liftSubrepresentationEquiv {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] {ρ : Representation k G V}
    (U : Subrepresentation ρ) (S : Subrepresentation U.toRepresentation) :
    S.toRepresentation.Equiv (liftSubrepresentation U S).toRepresentation :=
  Representation.Equiv.mk
    (S.toSubmodule.equivMapOfInjective U.toSubmodule.subtype Subtype.val_injective)
    fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- **Maschke's theorem in characteristic zero**: every representation of a finite group over a
field of characteristic zero is semisimple (completely reducible). -/
theorem isSemisimpleRepresentation_of_charZero
    {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    ρ.IsSemisimpleRepresentation := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  infer_instance

/-- Auxiliary strong-induction step for `exists_equiv_pi_irreducible`. -/
private theorem exists_equiv_pi_irreducible_of_finrank_le
    {k G : Type*} [Field k] [CharZero k] [Group G] [Finite G] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), Module.finrank k V ≤ m →
      ∃ (r : ℕ) (W : Fin r → Subrepresentation ρ),
        (∀ i, (W i).toRepresentation.IsIrreducible) ∧
        Nonempty (ρ.Equiv (Representation.pi fun i ↦ (W i).toRepresentation))
  | 0, V, _, _, _, ρ, hm => by
    have h0 : Module.finrank k V = 0 := Nat.eq_zero_of_le_zero hm
    have : Subsingleton V := Module.finrank_zero_iff.mp h0
    refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨Representation.Equiv.mk
      (LinearEquiv.ofLinearMap 0 0
        (LinearMap.ext fun f ↦ funext fun i ↦ Fin.elim0 i)
        (LinearMap.ext fun v ↦ Subsingleton.elim _ v))
      fun _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ Fin.elim0 i⟩⟩
  | m + 1, V, _, _, _, ρ, hm => by
    by_cases h0 : Module.finrank k V = 0
    · exact exists_equiv_pi_irreducible_of_finrank_le 0 ρ (Nat.le_zero.mpr h0)
    · have hpos : 0 < Module.finrank k V := Nat.pos_of_ne_zero h0
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      have hss : ρ.IsSemisimpleRepresentation := isSemisimpleRepresentation_of_charZero ρ
      obtain ⟨W₀, hAtom⟩ := exists_isAtom ρ
      have hW₀_irr : W₀.toRepresentation.IsIrreducible :=
        isIrreducible_toRepresentation_of_isAtom hAtom
      have hW₀_pos : 0 < Module.finrank k W₀.toSubmodule := hW₀_irr.finrank_pos
      obtain ⟨U, hCompl⟩ := exists_isCompl W₀
      have hsum : Module.finrank k W₀.toSubmodule + Module.finrank k U.toSubmodule =
          Module.finrank k V := by
        rw [← Module.finrank_prod]
        exact (Submodule.prodEquivOfIsCompl W₀.toSubmodule U.toSubmodule
          (Subrepresentation.isCompl_toSubmodule.mpr hCompl)).finrank_eq
      have hU_le : Module.finrank k U.toSubmodule ≤ m := by omega
      obtain ⟨r', W', hirr', ⟨e'⟩⟩ :=
        exists_equiv_pi_irreducible_of_finrank_le m U.toRepresentation hU_le
      let W_lift : Fin r' → Subrepresentation ρ := fun j ↦ liftSubrepresentation U (W' j)
      let W : Fin (r' + 1) → Subrepresentation ρ := Fin.cons W₀ W_lift
      have hirr : ∀ i : Fin (r' + 1), (W i).toRepresentation.IsIrreducible :=
        Fin.cases hW₀_irr fun j ↦
          isIrreducible_of_linearEquiv (liftSubrepresentationEquiv U (W' j)).toLinearEquiv
            (fun g v ↦ LinearMap.congr_fun
              ((liftSubrepresentationEquiv U (W' j)).isIntertwining' g) v)
            (hirr' j)
      let e_lift_pi : (Representation.pi fun j ↦ (W' j).toRepresentation).Equiv
          (Representation.pi fun j ↦ (W_lift j).toRepresentation) :=
        Representation.Equiv.mk (LinearEquiv.piCongrRight fun j ↦
          (liftSubrepresentationEquiv U (W' j)).toLinearEquiv)
          fun g ↦ LinearMap.ext fun f ↦ funext fun j ↦ by
            simpa [pi_apply] using
              LinearMap.congr_fun ((liftSubrepresentationEquiv U (W' j)).isIntertwining' g) (f j)
      let e_U : U.toRepresentation.Equiv
          (Representation.pi fun j ↦ (W_lift j).toRepresentation) :=
        e'.trans e_lift_pi
      let e_prod : (W₀.toRepresentation.prod U.toRepresentation).Equiv
          (W₀.toRepresentation.prod (Representation.pi fun j ↦ (W_lift j).toRepresentation)) :=
        Representation.Equiv.mk (LinearEquiv.refl k W₀.toSubmodule |>.prodCongr e_U.toLinearEquiv)
          fun g ↦ LinearMap.ext fun p ↦
            Prod.ext rfl (LinearMap.congr_fun (e_U.isIntertwining' g) p.2)
      let e_cons :
          (W₀.toRepresentation.prod
            (Representation.pi fun j ↦ (W_lift j).toRepresentation)).Equiv
          (Representation.pi fun i : Fin (r' + 1) ↦ (W i).toRepresentation) :=
        Representation.Equiv.mk
          { toFun p := Fin.cons (α := fun i ↦ (W i).toSubmodule) p.1 p.2
            map_add' p q := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
            map_smul' c p := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
            invFun f := (f 0, Fin.tail f)
            left_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
            right_inv f := Fin.cons_self_tail f }
          fun g ↦ LinearMap.ext fun p ↦ funext fun i ↦ by
            change Fin.cons (α := fun l ↦ (W l).toSubmodule) ((W₀.toRepresentation g) p.1)
              (((pi fun j ↦ (W_lift j).toRepresentation) g) p.2) i =
              ((pi fun l ↦ (W l).toRepresentation) g)
                (Fin.cons (α := fun l ↦ (W l).toSubmodule) p.1 p.2) i
            rw [pi_apply]
            exact Fin.cases rfl (fun j ↦ pi_apply (fun l ↦ (W_lift l).toRepresentation) g p.2 j) i
      exact ⟨r' + 1, W, hirr,
        ⟨(Subrepresentation.equivProdOfIsCompl hCompl).trans (e_prod.trans e_cons)⟩⟩

/-- **Complete reducibility of finite-dimensional representations in characteristic zero**: every
finite-dimensional representation of a finite group over a field of characteristic zero decomposes
as a finite product of irreducible subrepresentations. -/
theorem exists_equiv_pi_irreducible
    {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    ∃ (r : ℕ) (W : Fin r → Subrepresentation ρ),
      (∀ i, (W i).toRepresentation.IsIrreducible) ∧
      Nonempty (ρ.Equiv (Representation.pi fun i ↦ (W i).toRepresentation)) :=
  exists_equiv_pi_irreducible_of_finrank_le (Module.finrank k V) ρ le_rfl

/-- **Simultaneous matrix block-diagonalization in characteristic zero**: given a representation
`ρ` of a finite group over a field `k` of characteristic zero and a basis `b` of `V` indexed by
`Fin n`, there exist a family of positive-dimensional irreducible coordinate representations
`ρ_blk i : Representation k G (Fin (d i) → k)`, a coordinate bijection
`e : (Σ i : Fin r, Fin (d i)) ≃ Fin n`, and a single `g`-independent invertible change-of-basis
matrix `P : GL (Fin n) k` simultaneously conjugating all matrices `LinearMap.toMatrix b b (ρ g)`
into block-diagonal form. -/
theorem exists_invertible_matrix_blockDiagonal
    {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) {n : ℕ} (b : Module.Basis (Fin n) k V) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (ρ_blk : ∀ i, Representation k G (Fin (d i) → k))
      (e : (Σ i : Fin r, Fin (d i)) ≃ Fin n) (P : GL (Fin n) k),
      (∀ i, 0 < d i ∧ (ρ_blk i).IsIrreducible) ∧
      ∀ g : G,
        ((P⁻¹ : Matrix (Fin n) (Fin n) k) * LinearMap.toMatrix b b (ρ g) *
          (P : Matrix (Fin n) (Fin n) k)).submatrix e e =
        Matrix.blockDiagonal' fun i ↦
          LinearMap.toMatrix (Pi.basisFun k (Fin (d i))) (Pi.basisFun k (Fin (d i)))
            (ρ_blk i g) := by
  obtain ⟨r, W, hirr, ⟨e_rep⟩⟩ := exists_equiv_pi_irreducible ρ
  let d : Fin r → ℕ := fun i ↦ Module.finrank k (W i).toSubmodule
  let e_blk : ∀ i : Fin r, (W i).toSubmodule ≃ₗ[k] (Fin (d i) → k) :=
    fun i ↦ (Module.finBasis k (W i).toSubmodule).equivFun
  let ρ_blk : ∀ i : Fin r, Representation k G (Fin (d i) → k) := fun i ↦
    { toFun g := (e_blk i).conj ((W i).toRepresentation g)
      map_one' := by simp [Module.End.one_eq_id, LinearEquiv.conj_id]
      map_mul' g h := by simp [Module.End.mul_eq_comp, LinearEquiv.conj_comp] }
  have h_blk : ∀ i : Fin r, 0 < d i ∧ (ρ_blk i).IsIrreducible := fun i ↦
    ⟨(hirr i).finrank_pos, isIrreducible_of_linearEquiv (e_blk i)
      (fun g v ↦ by simp [ρ_blk, LinearEquiv.conj_apply_apply]) (hirr i)⟩
  let φ : V ≃ₗ[k] (∀ i : Fin r, Fin (d i) → k) :=
    e_rep.toLinearEquiv.trans (LinearEquiv.piCongrRight e_blk)
  have hφ_apply : ∀ (g : G) (v : V), φ (ρ g v) = Representation.pi ρ_blk g (φ v) := fun g v ↦ by
    funext i
    have h1 := congrFun (LinearMap.congr_fun (e_rep.isIntertwining' g) v) i
    simp only [φ, ρ_blk, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, pi_apply]
    exact congrArg (e_blk i) (by simpa [pi_apply] using h1)
  have hφ : ∀ (g : G) (x : ∀ i : Fin r, Fin (d i) → k),
      φ (ρ g (φ.symm x)) = Representation.pi ρ_blk g x := fun g x ↦ by
    rw [hφ_apply, φ.apply_symm_apply]
  let B_pi : Module.Basis (Σ i : Fin r, Fin (d i)) k (∀ i : Fin r, Fin (d i) → k) :=
    Pi.basis fun i ↦ Pi.basisFun k (Fin (d i))
  let B_V : Module.Basis (Σ i : Fin r, Fin (d i)) k V := B_pi.map φ.symm
  have hcard : Fintype.card (Σ i : Fin r, Fin (d i)) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis B_V, Module.finrank_eq_card_basis b]
  let e : (Σ i : Fin r, Fin (d i)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let b' : Module.Basis (Fin n) k V := B_V.reindex e
  let P : GL (Fin n) k :=
    { val := b.toMatrix b'
      inv := b'.toMatrix b
      val_inv := b.toMatrix_mul_toMatrix_flip b'
      inv_val := b'.toMatrix_mul_toMatrix_flip b }
  refine ⟨r, d, ρ_blk, e, P, h_blk, fun g ↦ ?_⟩
  have hconj :
      ((P⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * LinearMap.toMatrix b b (ρ g) *
        (P : Matrix (Fin n) (Fin n) k) =
      LinearMap.toMatrix b' b' (ρ g) :=
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b b' b (ρ g)
  rw [← Matrix.GeneralLinearGroup.coe_inv P, hconj]
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, b', B_V,
    Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,
    Module.Basis.map_repr, Module.Basis.map_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Matrix.blockDiagonal'_apply']
  rw [e.symm_apply_apply, e.symm_apply_apply]
  simp only [B_pi, Pi.basis_apply, Pi.basisFun_apply]
  rw [hφ, Pi.basis_repr]
  simp only [Pi.basisFun_repr, pi_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end Maschke

/-! ### 2. Character Theory and Hermitian Character Pairing -/

section CharacterComplex

/-- The character of a finite-dimensional complex representation evaluated at the identity element
equals the complex dimension of its underlying space. -/
theorem character_one_complex {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.character 1 = (Module.finrank ℂ V : ℂ) := ρ.char_one

/-- For a complex representation of a finite group, evaluating the character at `g⁻¹` yields the
complex conjugate of its value at `g`. -/
theorem character_inv_complex {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = starRingEnd ℂ (ρ.character g) := (ρ.conj_char g).symm

/-- The character of a complex group representation is invariant under group conjugation. -/
theorem character_conj_complex {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g h : G) :
    ρ.character (h * g * h⁻¹) = ρ.character g := ρ.char_conj g h

end CharacterComplex

section CharacterDirectSum

/-- The character of a binary product of finite-dimensional representations evaluates pointwise as
the sum of their characters. -/
theorem character_prod_apply {k G V₁ V₂ : Type*} [Field k] [Group G]
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g :=
  Representation.char_prod ρ₁ ρ₂ g

/-- The character of a finite product `Representation.pi μ` of finite-dimensional representations
is the sum of the component characters. -/
theorem character_pi {k G ι : Type*} [Field k] [Monoid G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] (μ : ∀ i, Representation k G (V i)) (g : G) :
    (Representation.pi μ).character g = ∑ i : ι, (μ i).character g := by
  have hpi : (Representation.pi μ) g = LinearMap.piMap (fun i ↦ μ i g) := by
    ext x i
    simp
  rw [Representation.character, hpi, LinearMap.trace_piMap]
  rfl

/-- The character of a multiplicity-indexed direct sum `directSumPow μ m` over a finite index type
evaluates to the multiplicity-weighted sum `∑ i : ι, (m i : k) * (μ i).character g`. -/
@[simp]
theorem character_directSumPow {k G ι : Type*} [Field k] [Group G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] (μ : ∀ i, Representation k G (V i)) (m : ι → ℕ) (g : G) :
    (directSumPow μ m).character g = ∑ i : ι, (m i : k) * (μ i).character g := by
  rw [directSumPow_def, character_pi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [character_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end CharacterDirectSum

section HermitianPairing

/-- Normalized Hermitian inner product `(Nat.card G : ℂ)⁻¹ * ∑ g : G, χ₁ g * conj (χ₂ g)` of two
complex-valued functions on a finite type `G`. -/
@[nolint defsWithUnderscore]
noncomputable def hermitianCharPairing {G : Type*} [Fintype G] (χ₁ χ₂ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ₁ g * starRingEnd ℂ (χ₂ g)

/-- Defining formula for `hermitianCharPairing`. -/
theorem hermitianCharPairing_def {G : Type*} [Fintype G] (χ₁ χ₂ : G → ℂ) :
    hermitianCharPairing χ₁ χ₂ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ₁ g * starRingEnd ℂ (χ₂ g) := (rfl)

/-- On characters of complex representations of a finite group, `hermitianCharPairing` agrees with
`TauCeti.ClassFunction.characterPairing`. -/
theorem hermitianCharPairing_character_eq_characterPairing
    {G V₁ V₂ : Type*} [Group G] [Fintype G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    hermitianCharPairing ρ₁.character ρ₂.character =
      TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter ρ₁)
        (TauCeti.ClassFunction.ofCharacter ρ₂) := by
  rw [hermitianCharPairing_def, TauCeti.ClassFunction.characterPairing_ofCharacter]
  simp only [conj_char]

/-- **First orthogonality for inequivalent irreducibles**: the Hermitian pairing of the characters
of two non-equivalent complex irreducible representations of a finite group vanishes. -/
theorem hermitianCharPairing_character_eq_zero_of_isEmpty_equiv {G V₁ V₂ : Type*} [Group G]
    [Fintype G] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] (h : IsEmpty (ρ₁.Equiv ρ₂)) :
    hermitianCharPairing ρ₁.character ρ₂.character = 0 := by
  rw [hermitianCharPairing_character_eq_characterPairing]
  exact TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero ρ₁ ρ₂ ⟨fun e ↦ h.elim e.symm⟩

/-- **Character irreducibility criterion**: a finite-dimensional complex representation `ρ` of a
finite group is irreducible if and only if `hermitianCharPairing ρ.character ρ.character = 1`. -/
theorem isIrreducible_iff_hermitianCharPairing_self_eq_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ hermitianCharPairing ρ.character ρ.character = 1 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hermitianCharPairing_character_eq_characterPairing]
  refine ⟨fun _ ↦ TauCeti.ClassFunction.characterPairing_ofCharacter_self ρ, fun h1 ↦ ?_⟩
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at h1
  have : ρ.IsSemisimpleRepresentation := isSemisimpleRepresentation_of_charZero ρ
  exact isIrreducible_of_finrank_intertwiningMap_self_eq_one (Nat.cast_eq_one.mp h1)

/-- **Multiplicity formula via character pairing**: if `ρ` is equivalent to `directSumPow μ m` for
a finite family `μ` of pairwise inequivalent complex irreducible representations of `G`, then
pairing `ρ.character` against `(μ j).character` recovers the multiplicity `(m j : ℂ)`. -/
theorem hermitianCharPairing_directSumPow_eq_multiplicity {G ι V : Type*} [Group G] [Fintype G]
    [Finite ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [AddCommGroup V] [Module ℂ V] (μ : ∀ i, Representation ℂ G (W i)) [∀ i, (μ i).IsIrreducible]
    (hμ : Pairwise fun i j ↦ IsEmpty ((μ i).Equiv (μ j))) {m : ι → ℕ} {ρ : Representation ℂ G V}
    (e : ρ.Equiv (directSumPow μ m)) (j : ι) :
    hermitianCharPairing ρ.character (μ j).character = (m j : ℂ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, FiniteDimensional ℂ (W i) := fun i ↦ (μ i).asModuleEquiv.finiteDimensional
  rw [char_iso e]
  have hlin : hermitianCharPairing (directSumPow μ m).character (μ j).character =
      ∑ i : ι, (m i : ℂ) * hermitianCharPairing (μ i).character (μ j).character := by
    simp only [hermitianCharPairing_def, character_directSumPow, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hlin, Finset.sum_eq_single j]
  · rw [(isIrreducible_iff_hermitianCharPairing_self_eq_one (μ j)).mp inferInstance, mul_one]
  · intro i _ hij
    rw [hermitianCharPairing_character_eq_zero_of_isEmpty_equiv (hμ hij), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Number of complex irreducible characters**: for any finite group `G`, the cardinality of
`TauCeti.irreducibleCharacters ℂ G` equals the cardinality of `ConjClasses G`. -/
theorem card_irreducibleCharacters_complex_eq_card_conjClasses (G : Type*) [Group G] [Finite G] :
    Nat.card (TauCeti.irreducibleCharacters ℂ G) = Nat.card (ConjClasses G) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact TauCeti.card_irreducibleCharacters ℂ G

end HermitianPairing

/-! ### 3. Induced / Coinduced Representations and Character Formulas -/

section CoindModel

section CoindCoset

variable {k G W : Type*} [CommRing k] [Group G] {H : Subgroup G}
  [AddCommGroup W] [Module k W]

/-- Linear equivalence identifying the coinduced space `Representation.coindV H.subtype θ` with
functions on the right coset space `Quotient (QuotientGroup.rightRel H) → W`, sending `f` to its
values at the chosen right-coset representatives `q.out`. -/
@[nolint defsWithUnderscore]
noncomputable def coindVEquivRightCosetFun (θ : Representation k H W) :
    Representation.coindV H.subtype θ ≃ₗ[k] (Quotient (QuotientGroup.rightRel H) → W) :=
  TauCeti.Rep.coindSubtypeEquivPi (Rep.of θ)

/-- Defining formula for `coindVEquivRightCosetFun`. -/
theorem coindVEquivRightCosetFun_def (θ : Representation k H W) :
    coindVEquivRightCosetFun θ = TauCeti.Rep.coindSubtypeEquivPi (Rep.of θ) := (rfl)

@[simp, grind =]
theorem coindVEquivRightCosetFun_apply (θ : Representation k H W)
    (f : Representation.coindV H.subtype θ) (q : Quotient (QuotientGroup.rightRel H)) :
    coindVEquivRightCosetFun θ f q = f.1 q.out := by
  rw [coindVEquivRightCosetFun_def]
  exact TauCeti.Rep.coindSubtypeEquivPi_apply (Rep.of θ) f q

@[simp]
theorem coindVEquivRightCosetFun_symm_apply (θ : Representation k H W)
    (x : Quotient (QuotientGroup.rightRel H) → W) (g : G) :
    ((coindVEquivRightCosetFun θ).symm x).1 g =
      θ (TauCeti.Rep.rightCosetFactor (S := H) g) (x (Quotient.mk'' g)) := by
  rw [coindVEquivRightCosetFun_def]
  exact TauCeti.Rep.coindSubtypeEquivPi_symm_apply (Rep.of θ) x g

end CoindCoset

/-- Coinduction from a finite-index subgroup preserves finite-dimensionality. -/
scoped instance instFiniteDimensionalCoindV
    {k G W : Type*} [Field k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (θ : Representation k H W) :
    FiniteDimensional k (Representation.coindV H.subtype θ) := by
  let : DecidableRel (QuotientGroup.rightRel H) := Classical.decRel _
  let := H.fintypeQuotientOfFiniteIndex
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := QuotientGroup.fintypeQuotientRightRel
  exact (coindVEquivRightCosetFun θ).symm.finiteDimensional

/-- **Dimension of a coinduced representation**: for a finite-index subgroup `H ≤ G`, the dimension
of `Representation.coindV H.subtype θ` equals `H.index * Module.finrank k W`. -/
theorem finrank_coindV {k G W : Type*} [Field k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [AddCommGroup W] [Module k W]
    (θ : Representation k H W) :
    Module.finrank k (Representation.coindV H.subtype θ) = H.index * Module.finrank k W := by
  let : DecidableRel (QuotientGroup.rightRel H) := Classical.decRel _
  let := H.fintypeQuotientOfFiniteIndex
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := QuotientGroup.fintypeQuotientRightRel
  rw [LinearEquiv.finrank_eq (coindVEquivRightCosetFun θ)]
  by_cases hW : FiniteDimensional k W
  · rw [Module.finrank_pi_fintype]
    simp [QuotientGroup.card_quotient_rightRel, Subgroup.index_eq_card]
  · let q : Quotient (QuotientGroup.rightRel H) := Quotient.mk'' 1
    have hpi : ¬FiniteDimensional k (Quotient (QuotientGroup.rightRel H) → W) := fun _ ↦
      hW (.of_surjective (LinearMap.proj (R := k) (φ := fun _ ↦ W) q) (LinearMap.proj_surjective q))
    rw [Module.finrank_of_not_finite hpi, Module.finrank_of_not_finite hW, mul_zero]

/-- Equivariant equivalence `Representation.ind H.subtype θ ≃ Representation.coind H.subtype θ` for
a finite-index subgroup `H ≤ G` across arbitrary universes. -/
private noncomputable def indEquivCoindSubtype {k G W : Type*} [CommRing k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [AddCommGroup W] [Module k W]
    (θ : Representation k H W) :
    (Representation.ind H.subtype θ).Equiv (Representation.coind H.subtype θ) := by
  let : DecidableRel (QuotientGroup.rightRel H) := Classical.decRel _
  let := H.fintypeQuotientOfFiniteIndex
  let e : IndV H.subtype θ ≃ₗ[k] coindV H.subtype θ :=
    LinearEquiv.ofLinearMap (Rep.indToCoind (Rep.of θ)) (Rep.coindToInd (Rep.of θ))
      (Rep.coindToInd_indToCoind (Rep.of θ)) (Rep.indToCoind_coindToInd (Rep.of θ))
  refine Representation.Equiv.mk e fun g ↦
    IndV.hom_ext _ _ fun x ↦ LinearMap.ext fun w ↦ Subtype.ext <| funext fun y ↦ ?_
  have hlhs : (((e.toLinearMap ∘ₗ Representation.ind H.subtype θ g) ∘ₗ IndV.mk H.subtype θ x)
      w).1 y = (Rep.indToCoind (Rep.of θ) (IndV.mk H.subtype θ (x * g⁻¹) w)).1 y := by
    change (Rep.indToCoind (Rep.of θ) (Representation.ind H.subtype θ g
      (IndV.mk H.subtype θ x w))).1 y = _
    rw [Representation.ind_mk]
  have hrhs : (((Representation.coind H.subtype θ g ∘ₗ e.toLinearMap) ∘ₗ IndV.mk H.subtype θ x)
      w).1 y = (Rep.indToCoind (Rep.of θ) (IndV.mk H.subtype θ x w)).1 (y * g) := rfl
  rw [hlhs, hrhs]
  have h1 := congrFun (TauCeti.indToCoind_mk (A := Rep.of θ) (x * g⁻¹) w) y
  have h2 := congrFun (TauCeti.indToCoind_mk (A := Rep.of θ) x w) (y * g)
  exact h1.trans ((Rep.indToCoindAux_fst_mul_inv (A := Rep.of θ) x g y w).trans h2.symm)

/-- Functorial equivalence on `Representation.coind` induced by an equivalence of subgroup
representations. -/
private def coindEquivOfEquiv {k G H W₁ W₂ : Type*} [Semiring k] [Monoid G] [Monoid H]
    (φ : H →* G) [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {θ₁ : Representation k H W₁} {θ₂ : Representation k H W₂} (e : θ₁.Equiv θ₂) :
    (Representation.coind φ θ₁).Equiv (Representation.coind φ θ₂) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (Representation.coindMap φ e.toIntertwiningMap).toLinearMap
      (Representation.coindMap φ e.symm.toIntertwiningMap).toLinearMap
      (by
        ext f g
        simp)
      (by
        ext f g
        simp))
    fun g ↦ (Representation.coindMap φ e.toIntertwiningMap).isIntertwining' g

/-- For a finite-index subgroup `H ≤ G`, the character of `Representation.coind H.subtype θ` agrees
with the character of `Representation.ind H.subtype θ`. -/
theorem character_coind_eq_character_ind {k G W : Type*} [Field k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [AddCommGroup W] [Module k W] (θ : Representation k H W) :
    (Representation.coind H.subtype θ).character = (Representation.ind H.subtype θ).character :=
  (char_iso (indEquivCoindSubtype θ)).symm

/-- For a finite-index subgroup `H ≤ G` and finite-dimensional `θ`, the character of
`Representation.coind H.subtype θ` agrees with that of `TauCeti.indFDRep (FDRep.ofShrink θ)`. -/
theorem character_coind_eq_character_indFDRep {k G W : Type*} [Field k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (θ : Representation k H W) :
    (Representation.coind H.subtype θ).character =
      (TauCeti.indFDRep (FDRep.ofShrink θ)).character := by
  funext u
  rw [← char_iso (coindEquivOfEquiv H.subtype (FDRep.ofShrinkEquiv θ)),
    character_coind_eq_character_ind, ← TauCeti.character_indFDRep (FDRep.ofShrink θ) u]

end CoindModel

section InducedCharacter

/-- **Coset-representative formula for the induced character**: for a finite-index subgroup `H ≤ G`
and a finite-dimensional representation `θ` of `H`, `(Representation.coind H.subtype θ).character u`
sums `θ.character (r⁻¹ u r)` over those left cosets `r : G ⧸ H` whose representative `r.out`
conjugates `u` into `H`. -/
theorem character_coind_eq_sum_quotient {k G W : Type*} [Field k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [Fintype (G ⧸ H)] [DecidablePred (· ∈ H)]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (θ : Representation k H W) (u : G) :
    (Representation.coind H.subtype θ).character u =
      ∑ r : G ⧸ H, if hr : (Quotient.out r)⁻¹ * u * Quotient.out r ∈ H then
        θ.character ⟨(Quotient.out r)⁻¹ * u * Quotient.out r, hr⟩ else 0 := by
  rw [character_coind_eq_character_indFDRep θ,
    TauCeti.character_indFDRep_sum_quotient (FDRep.ofShrink θ) u,
    Subsingleton.elim (Fintype.ofFinite (G ⧸ H)) ‹Fintype (G ⧸ H)›]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : (Quotient.out r)⁻¹ * u * Quotient.out r ∈ H <;> simp [hr]

/-- **Arbitrary-transversal formula for the induced character**: the left-coset sum for
`(Representation.coind H.subtype θ).character u` holds for any section `rep : G ⧸ H → G` choosing a
representative from each left coset `G ⧸ H`. -/
theorem character_coind_eq_sum_transversal {k G W : Type*} [Field k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] [Fintype (G ⧸ H)] [DecidablePred (· ∈ H)]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (θ : Representation k H W) (rep : G ⧸ H → G) (hrep : ∀ r : G ⧸ H, Quotient.mk'' (rep r) = r)
    (u : G) :
    (Representation.coind H.subtype θ).character u =
      ∑ r : G ⧸ H, if hr : (rep r)⁻¹ * u * rep r ∈ H then
        θ.character ⟨(rep r)⁻¹ * u * rep r, hr⟩ else 0 := by
  rw [character_coind_eq_sum_quotient θ u]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrel : QuotientGroup.leftRel H (Quotient.out r) (rep r) :=
    Quotient.exact' ((Quotient.out_eq' r).trans (hrep r).symm)
  let h : H := ⟨(Quotient.out r)⁻¹ * rep r, QuotientGroup.leftRel_apply.mp hrel⟩
  have hmul : rep r = Quotient.out r * h.1 := by
    change rep r = Quotient.out r * ((Quotient.out r)⁻¹ * rep r)
    group
  have hconj : (rep r)⁻¹ * u * rep r =
      h.1⁻¹ * ((Quotient.out r)⁻¹ * u * Quotient.out r) * h.1 := by
    rw [hmul]
    group
  by_cases hr : (Quotient.out r)⁻¹ * u * Quotient.out r ∈ H
  · have hr' : (rep r)⁻¹ * u * rep r ∈ H := by
      rw [hconj]
      exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hr) h.2
    rw [dite_eq_left hr, dite_eq_left hr']
    have hsub : (⟨(rep r)⁻¹ * u * rep r, hr'⟩ : H) =
        h⁻¹ * ⟨(Quotient.out r)⁻¹ * u * Quotient.out r, hr⟩ * h := Subtype.ext hconj
    rw [hsub]
    simpa [inv_inv] using (θ.char_conj ⟨(Quotient.out r)⁻¹ * u * Quotient.out r, hr⟩ h⁻¹).symm
  · have hr' : (rep r)⁻¹ * u * rep r ∉ H := fun hmem ↦ hr <| by
      have hback : (Quotient.out r)⁻¹ * u * Quotient.out r =
          h.1 * ((rep r)⁻¹ * u * rep r) * h.1⁻¹ := by
        rw [hconj]
        group
      rw [hback]
      exact H.mul_mem (H.mul_mem h.2 hmem) (H.inv_mem h.2)
    rw [dite_eq_right hr, dite_eq_right hr']

/-- **Whole-group formula for the complex induced character**: for a subgroup `H` of a finite group
`G` and a finite-dimensional complex representation `θ` of `H`,
`(Representation.coind H.subtype θ).character u` equals `(Nat.card H : ℂ)⁻¹` times the sum of
`θ.character (s⁻¹ u s)` over all `s : G` with `s⁻¹ u s ∈ H`. -/
theorem character_coind_eq_card_inv_mul_sum {G W : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (θ : Representation ℂ H W) (u : G) :
    (Representation.coind H.subtype θ).character u =
      (Nat.card H : ℂ)⁻¹ * ∑ s : G,
        if hs : s⁻¹ * u * s ∈ H then θ.character ⟨s⁻¹ * u * s, hs⟩ else 0 := by
  have hH : IsUnit (Nat.card H : ℂ) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [character_coind_eq_character_indFDRep θ, TauCeti.character_ind hH (FDRep.ofShrink θ) u]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s⁻¹ * u * s ∈ H <;> simp [hs]

/-- Whenever `1 < Nat.card H` and `W` is nontrivial, the unnormalized whole-group sum at `1 : G`
strictly differs from `(Representation.coind H.subtype θ).character 1`. -/
theorem character_coind_one_ne_sum_of_one_lt_card {G W : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [DecidablePred (· ∈ H)]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (hH : 1 < Nat.card H) (θ : Representation ℂ H W) :
    (Representation.coind H.subtype θ).character 1 ≠
      ∑ s : G, if hs : s⁻¹ * 1 * s ∈ H then θ.character ⟨s⁻¹ * 1 * s, hs⟩ else 0 := by
  have hdeg_pos : 0 < Module.finrank ℂ W := Module.finrank_pos
  have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero
  have hlhs : (Representation.coind H.subtype θ).character 1 =
      ((H.index * Module.finrank ℂ W : ℕ) : ℂ) := by rw [char_one, finrank_coindV, Nat.cast_mul]
  have hrhs : (∑ s : G, if hs : s⁻¹ * 1 * s ∈ H then θ.character ⟨s⁻¹ * 1 * s, hs⟩ else 0) =
      ((Nat.card G * Module.finrank ℂ W : ℕ) : ℂ) := by
    have hterm : ∀ s : G, (if hs : s⁻¹ * 1 * s ∈ H then θ.character ⟨s⁻¹ * 1 * s, hs⟩ else 0) =
        (Module.finrank ℂ W : ℂ) := fun s ↦ by
      have hs1 : s⁻¹ * 1 * s = 1 := by group
      have hmem : s⁻¹ * 1 * s ∈ H := by
        rw [hs1]
        exact H.one_mem
      rw [dite_eq_left hmem, (Subtype.ext hs1 : (⟨s⁻¹ * 1 * s, hmem⟩ : H) = 1), char_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_mul]
  rw [hlhs, hrhs, ne_eq, Nat.cast_inj]
  have hmul : H.index * Nat.card H = Nat.card G := H.index_mul_card
  intro heq
  have := Nat.eq_of_mul_eq_mul_right hdeg_pos heq
  nlinarith

/-- Concrete counterexample on the non-abelian symmetric group `Equiv.Perm (Fin 3)` (`|G| = 6`)
with `H = ⊤` and the 1-dimensional trivial representation showing that omitting `(Nat.card H : ℂ)⁻¹`
falsifies the whole-group induced character sum at `1`. -/
theorem character_coind_ne_unnormalized_sum_perm_fin_three
    [DecidablePred (· ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))))] :
    (Representation.coind (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype
        (Representation.trivial ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) ℂ)).character 1 ≠
      ∑ s : Equiv.Perm (Fin 3),
        if hs : s⁻¹ * 1 * s ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) then
          (Representation.trivial ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) ℂ).character
            ⟨s⁻¹ * 1 * s, hs⟩
        else 0 := by
  apply character_coind_one_ne_sum_of_one_lt_card
  rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

end InducedCharacter

end Papers.arxiv_2507_08397
