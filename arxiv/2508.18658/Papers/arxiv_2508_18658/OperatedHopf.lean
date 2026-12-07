module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Coalgebra.Quotient

/-!
# Symmetric 1-Cocycles, Goncharov Rota-Baxter Operators, and Operated Hopf Algebras

This module formalizes in Lean with standard axioms the general coalgebraic, Hopf-algebraic, and
operated-algebraic framework of Foissy, Peng, Xie, and Zhang (`arXiv:2508.18658v1`):

1. **Cartier-Quillen and symmetric 1-cocycles**: the 1-cocycle equation
   `Δ ∘ L = (L ⊗ id) ∘ δ_D + (id ⊗ L) ∘ δ_G` for linear maps from a bicomodule `(B, δ_G, δ_D)` into
   a coalgebra `C`, specialization to the symmetric 1-cocycle condition
   `Δ ∘ L = (L ⊗ id + id ⊗ L) ∘ Δ`, module closure properties, counit vanishing over cancelative
   scalars and commutative rings, and comparison with the Connes-Kreimer 1-cocycle condition.
2. **Goncharov Rota-Baxter operators on cocommutative Hopf algebras**: the ternary Sweedler
   contraction `a₁ ⊗ (a₂ ⊗ a₃) ↦ a₁ B(a₂) b S(B(a₃))`, coalgebraic Rota-Baxter operators `B` on a
   cocommutative Hopf algebra `H`, Sweedler sum characterization, and the unconditional proof that
   the antipode `S` is a Rota-Baxter operator on every cocommutative Hopf algebra.
3. **Operated monoids, algebras, bialgebras, Hopf algebras, and cocycle coideals**: `Ω`-operated
   monoids and algebras with bundled morphisms, `Ω`-operated bialgebra morphisms and equivalences
   (automatically preserving the antipode on `Ω`-operated Hopf algebras), `Ω`-cocycle bialgebras and
   Hopf algebras, and the theorem that each operator image `P_ω(H)` is a `P_ω`-operated coideal
   while `⨆ ω, P_ω(H)` is an `Ω`-operated coideal, together with non-degenerate instantiations on
   the polynomial Hopf algebra `R[X]`.

## Main declarations

- `Papers.«arxiv-2508.18658».IsCartierQuillenOneCocycle`, `IsSymmetricOneCocycle`,
  `IsConnesKreimerOneCocycle`, `symmetricTensorOp`: Cartier-Quillen, symmetric, and Connes-Kreimer
  1-cocycle conditions and the symmetric tensor endomorphism `L ⊗ id + id ⊗ L`.
- `Papers.«arxiv-2508.18658».goncharovContract`, `IsHopfRotaBaxterOp`,
  `isHopfRotaBaxterOp_antipode`: Goncharov Rota-Baxter operators on cocommutative Hopf algebras and
  proof that the antipode is a Rota-Baxter operator.
- `Papers.«arxiv-2508.18658».OperatedMonoid`, `OperatedMonoidHom`, `OperatedAlgebra`,
  `OperatedAlgHom`, `OperatedBialgHom`, `OperatedBialgEquiv`: operated monoids, algebras, bialgebra
  morphisms, and bialgebra equivalences.
- `Papers.«arxiv-2508.18658».IsCocycleBialgebra`, `IsCocycleHopfAlgebra`, `counit_op_eq_zero`,
  `isCoideal_range_op`, `IsSingleOperatedCoideal`, `IsOmegaOperatedCoideal`,
  `isSingleOperatedCoideal_range_op`, `isOmegaOperatedCoideal_iSup_range_op`: `Ω`-cocycle
  bialgebras and operated coideal structure of operator images.

## Source correspondence

- Section 2.2 (`arXiv:2508.18658v1`, lines 811–829):
  `IsCartierQuillenOneCocycle`, `IsSymmetricOneCocycle`, `symmetricTensorOp`,
  `isSymmetricOneCocycle_iff_cartierQuillen`, `isSymmetricOneCocycle_iff_comul_eq`.
- Section 2.2, Remark 2.5(a) (`arXiv:2508.18658v1`, lines 830–844):
  `connesKreimerRightCoaction`, `IsConnesKreimerOneCocycle`,
  `isConnesKreimerOneCocycle_iff_cartierQuillen`,
  `isSymmetricOneCocycle_and_isConnesKreimerOneCocycle_iff`.
- Section 2.2, Remark 2.5(b) (`arXiv:2508.18658v1`, lines 845–851): expository literature context
  discussing Moerdijk's Hopf operads $\mathbb{P}$ and $\mathbb{P}[t]$-algebras on $H \otimes H$
  (left unformalized as those concepts are not defined in the source paper).
- Section 3.2, Definition 3.5 and Lemma 3.6 (`arXiv:2508.18658v1`, lines 1894–1903):
  `goncharovContract`, `IsHopfRotaBaxterOp`, `isHopfRotaBaxterOp_iff_repr`,
  `isHopfRotaBaxterOp_antipode`.
- Section 4.1, Definition 4.1 (`arXiv:2508.18658v1`, lines 1923–1929): `OperatedMonoid`,
  `OperatedMonoidHom`, `OperatedAlgebra`, `OperatedAlgHom`.
- Section 4.2, Definition 4.3 (`arXiv:2508.18658v1`, lines 1952–1958):
  `OperatedBialgHom`, `OperatedBialgHom.map_antipode`, `OperatedBialgEquiv`.
- Section 4.2, Definition 4.4(a) and Proposition 4.5 (`arXiv:2508.18658v1`, lines 1995–2048):
  `IsCocycleBialgebra`, `IsCocycleHopfAlgebra`, `counit_op_eq_zero`, `isCoideal_range_op`,
  `IsSingleOperatedCoideal`, `IsOmegaOperatedCoideal`, `isSingleOperatedCoideal_range_op`,
  `isOmegaOperatedCoideal_iSup_range_op`, `isOmegaOperatedCoideal_range_op_of_subsingleton`.

## Formalization notes

- Proposition 4.5 (`arXiv:2508.18658v1`, lines 2014–2048) states that
  $P_\omega(H)$ is an operated coideal of any $\Omega$-cocycle bialgebra $H$ (without defining
  operated coideals in the compiled text; its proof verifies only `Submodule.IsCoideal`). Each
  $P_\omega(H)$ satisfies `IsSingleOperatedCoideal` (`isSingleOperatedCoideal_range_op`), while
  `IsOmegaOperatedCoideal` holds for `⨆ ω, P_ω(H)` (`isOmegaOperatedCoideal_iSup_range_op`) or
  when `Subsingleton Ω` (`isOmegaOperatedCoideal_range_op_of_subsingleton`), and fails for single
  operator ranges when `|Ω| ≥ 2` (see `not_isOmegaOperatedCoideal_range_graftOp` and
  `counterexample_range_op_not_omegaOperatedCoideal` in `CocycleBialgebra.lean`).
-/

public section
open scoped TensorProduct

namespace Papers.arxiv_2508_18658

/-! ### Cartier-Quillen 1-cocycles and symmetric 1-cocycles -/

section Cocycle

variable {R B C : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C]

/-- Symmetric tensor-square extension `L ⊗ \mathrm{id}_C + \mathrm{id}_C ⊗ L` of an `R`-linear
endomorphism `L : C →ₗ[R] C`. -/
@[expose] noncomputable def symmetricTensorOp (L : C →ₗ[R] C) : C ⊗[R] C →ₗ[R] C ⊗[R] C :=
  TensorProduct.map L LinearMap.id + TensorProduct.map LinearMap.id L
/-- Definitional unfolding of `symmetricTensorOp`. -/
theorem symmetricTensorOp_def (L : C →ₗ[R] C) :
    symmetricTensorOp L = TensorProduct.map L LinearMap.id + TensorProduct.map LinearMap.id L := rfl
/-- `symmetricTensorOp L` agrees with `L.rTensor C + L.lTensor C`. -/
theorem symmetricTensorOp_eq_rTensor_add_lTensor (L : C →ₗ[R] C) :
    symmetricTensorOp L = L.rTensor C + L.lTensor C :=
  TensorProduct.ext' fun x y ↦ by simp [symmetricTensorOp]
/-- Action of `symmetricTensorOp L` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =] theorem symmetricTensorOp_tmul (L : C →ₗ[R] C) (x y : C) :
    symmetricTensorOp L (x ⊗ₜ[R] y) = L x ⊗ₜ[R] y + x ⊗ₜ[R] L y := by simp [symmetricTensorOp]

section Coalgebra
variable [Coalgebra R C]

/-- Cartier-Quillen 1-cocycle condition
`Δ ∘ L = (L ⊗ \mathrm{id}_C) ∘ δ_D + (\mathrm{id}_C ⊗ L) ∘ δ_G` for an `R`-linear map
`L : B →ₗ[R] C` with respect to left and right coaction maps `δG : B →ₗ[R] C ⊗[R] B` and
`δD : B →ₗ[R] B ⊗[R] C`. -/
def IsCartierQuillenOneCocycle (δG : B →ₗ[R] C ⊗[R] B) (δD : B →ₗ[R] B ⊗[R] C)
    (L : B →ₗ[R] C) : Prop :=
  Coalgebra.comul ∘ₗ L = L.rTensor C ∘ₗ δD + L.lTensor C ∘ₗ δG
/-- Definitional unfolding of `IsCartierQuillenOneCocycle`. -/
theorem isCartierQuillenOneCocycle_def (δG : B →ₗ[R] C ⊗[R] B) (δD : B →ₗ[R] B ⊗[R] C)
    (L : B →ₗ[R] C) :
    IsCartierQuillenOneCocycle δG δD L ↔
      Coalgebra.comul ∘ₗ L = L.rTensor C ∘ₗ δD + L.lTensor C ∘ₗ δG := Iff.rfl
/-- Pointwise characterization of `IsCartierQuillenOneCocycle`. -/
@[simp, grind =] theorem isCartierQuillenOneCocycle_iff (δG : B →ₗ[R] C ⊗[R] B)
    (δD : B →ₗ[R] B ⊗[R] C) (L : B →ₗ[R] C) :
    IsCartierQuillenOneCocycle δG δD L ↔
      ∀ x : B, Coalgebra.comul (L x) = L.rTensor C (δD x) + L.lTensor C (δG x) := by
  rw [isCartierQuillenOneCocycle_def, LinearMap.ext_iff]; rfl
/-- Pointwise comultiplication identity for a Cartier-Quillen 1-cocycle `L`. -/
theorem IsCartierQuillenOneCocycle.comul_apply {δG : B →ₗ[R] C ⊗[R] B} {δD : B →ₗ[R] B ⊗[R] C}
    {L : B →ₗ[R] C} (hL : IsCartierQuillenOneCocycle δG δD L) (x : B) :
    Coalgebra.comul (L x) = L.rTensor C (δD x) + L.lTensor C (δG x) :=
  (isCartierQuillenOneCocycle_iff δG δD L).mp hL x
/-- The zero map is a Cartier-Quillen 1-cocycle for any coaction pair `(δG, δD)`. -/
theorem isCartierQuillenOneCocycle_zero (δG : B →ₗ[R] C ⊗[R] B) (δD : B →ₗ[R] B ⊗[R] C) :
    IsCartierQuillenOneCocycle δG δD (0 : B →ₗ[R] C) := by simp
/-- Cartier-Quillen 1-cocycles are closed under addition. -/
theorem IsCartierQuillenOneCocycle.add {δG : B →ₗ[R] C ⊗[R] B} {δD : B →ₗ[R] B ⊗[R] C}
    {L₁ L₂ : B →ₗ[R] C} (h₁ : IsCartierQuillenOneCocycle δG δD L₁)
    (h₂ : IsCartierQuillenOneCocycle δG δD L₂) :
    IsCartierQuillenOneCocycle δG δD (L₁ + L₂) := by
  rw [isCartierQuillenOneCocycle_iff]; intro x
  rw [LinearMap.add_apply, map_add, h₁.comul_apply, h₂.comul_apply, LinearMap.rTensor_add,
    LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.add_apply, add_add_add_comm]
/-- Cartier-Quillen 1-cocycles are closed under scalar multiplication. -/
theorem IsCartierQuillenOneCocycle.smul {δG : B →ₗ[R] C ⊗[R] B} {δD : B →ₗ[R] B ⊗[R] C}
    {L : B →ₗ[R] C} (r : R) (hL : IsCartierQuillenOneCocycle δG δD L) :
    IsCartierQuillenOneCocycle δG δD (r • L) := by
  rw [isCartierQuillenOneCocycle_iff]; intro x
  rw [LinearMap.smul_apply, map_smul, hL.comul_apply, LinearMap.rTensor_smul,
    LinearMap.lTensor_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_add]

/-- Symmetric 1-cocycle condition `Δ ∘ L = (L ⊗ \mathrm{id}_C) ∘ Δ + (\mathrm{id}_C ⊗ L) ∘ Δ` for an
`R`-linear endomorphism `L : C →ₗ[R] C` of an `R`-coalgebra `C`. -/
def IsSymmetricOneCocycle (L : C →ₗ[R] C) : Prop :=
  Coalgebra.comul ∘ₗ L = L.rTensor C ∘ₗ Coalgebra.comul + L.lTensor C ∘ₗ Coalgebra.comul
/-- Definitional unfolding of `IsSymmetricOneCocycle`. -/
theorem isSymmetricOneCocycle_def (L : C →ₗ[R] C) :
    IsSymmetricOneCocycle L ↔
      Coalgebra.comul ∘ₗ L = L.rTensor C ∘ₗ Coalgebra.comul + L.lTensor C ∘ₗ Coalgebra.comul :=
  Iff.rfl
/-- Pointwise characterization of `IsSymmetricOneCocycle`. -/
@[simp, grind =] theorem isSymmetricOneCocycle_iff (L : C →ₗ[R] C) :
    IsSymmetricOneCocycle L ↔
      ∀ x : C, Coalgebra.comul (L x) =
        L.rTensor C (Coalgebra.comul x) + L.lTensor C (Coalgebra.comul x) := by
  rw [isSymmetricOneCocycle_def, LinearMap.ext_iff]; rfl
/-- Pointwise comultiplication identity for a symmetric 1-cocycle `L`. -/
theorem IsSymmetricOneCocycle.comul_apply {L : C →ₗ[R] C} (hL : IsSymmetricOneCocycle L) (x : C) :
    Coalgebra.comul (L x) = L.rTensor C (Coalgebra.comul x) + L.lTensor C (Coalgebra.comul x) :=
  (isSymmetricOneCocycle_iff L).mp hL x
/-- `L : C →ₗ[R] C` satisfies `IsSymmetricOneCocycle` if and only if it is a Cartier-Quillen
1-cocycle for the diagonal bicomodule `(C, Δ, Δ)`. -/
theorem isSymmetricOneCocycle_iff_cartierQuillen (L : C →ₗ[R] C) :
    IsSymmetricOneCocycle L ↔
      IsCartierQuillenOneCocycle (Coalgebra.comul (R := R) (A := C))
        (Coalgebra.comul (R := R) (A := C)) L := Iff.rfl
/-- Characterization of `IsSymmetricOneCocycle` in terms of `symmetricTensorOp`. -/
theorem isSymmetricOneCocycle_iff_comul_eq (L : C →ₗ[R] C) :
    IsSymmetricOneCocycle L ↔
      ∀ x : C, Coalgebra.comul (L x) = symmetricTensorOp L (Coalgebra.comul x) := by
  rw [isSymmetricOneCocycle_iff, symmetricTensorOp_eq_rTensor_add_lTensor]; rfl
/-- The zero endomorphism satisfies `IsSymmetricOneCocycle`. -/
theorem isSymmetricOneCocycle_zero : IsSymmetricOneCocycle (0 : C →ₗ[R] C) := by simp
/-- Symmetric 1-cocycles are closed under addition. -/
theorem IsSymmetricOneCocycle.add {L₁ L₂ : C →ₗ[R] C} (h₁ : IsSymmetricOneCocycle L₁)
    (h₂ : IsSymmetricOneCocycle L₂) : IsSymmetricOneCocycle (L₁ + L₂) :=
  IsCartierQuillenOneCocycle.add h₁ h₂
/-- Symmetric 1-cocycles are closed under scalar multiplication. -/
theorem IsSymmetricOneCocycle.smul {L : C →ₗ[R] C} (r : R) (hL : IsSymmetricOneCocycle L) :
    IsSymmetricOneCocycle (r • L) := IsCartierQuillenOneCocycle.smul r hL
variable (R C) in
/-- The `R`-submodule of symmetric 1-cocycles inside `C →ₗ[R] C`. -/
def symmetricOneCocycleSubmodule : Submodule R (C →ₗ[R] C) where
  carrier := {L : C →ₗ[R] C | IsSymmetricOneCocycle L}
  zero_mem' := isSymmetricOneCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hL := hL.smul r
/-- Membership in `symmetricOneCocycleSubmodule R C` is `IsSymmetricOneCocycle`. -/
@[simp, grind =] theorem mem_symmetricOneCocycleSubmodule {L : C →ₗ[R] C} :
    L ∈ symmetricOneCocycleSubmodule R C ↔ IsSymmetricOneCocycle L := Iff.rfl
/-- For any symmetric 1-cocycle `L : C →ₗ[R] C`, the counit of `L x` satisfies the idempotent
additive equation `ε(L x) = ε(L x) + ε(L x)`, hence vanishes whenever `R` has cancelative
addition. -/
theorem IsSymmetricOneCocycle.counit_apply_eq_zero [IsCancelAdd R] {L : C →ₗ[R] C}
    (hL : IsSymmetricOneCocycle L) (x : C) : Coalgebra.counit (R := R) (L x) = 0 := by
  let g : C ⊗[R] C →ₗ[R] R :=
    Coalgebra.counit ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R)).rTensor C
  have hg_comul (y : C) : g (Coalgebra.comul y) = Coalgebra.counit y := by simp [g]
  have hg_r (t : C ⊗[R] C) : g (L.rTensor C t) =
      Coalgebra.counit (L (TensorProduct.rid R C ((Coalgebra.counit (R := R)).lTensor C t))) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [g, mul_comm]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hg_l (t : C ⊗[R] C) : g (L.lTensor C t) =
      Coalgebra.counit (L (TensorProduct.lid R C ((Coalgebra.counit (R := R)).rTensor C t))) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [g]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hdouble : Coalgebra.counit (R := R) (L x) + Coalgebra.counit (R := R) (L x) =
      Coalgebra.counit (R := R) (L x) + 0 := by
    calc Coalgebra.counit (R := R) (L x) + Coalgebra.counit (R := R) (L x)
        = g (L.rTensor C (Coalgebra.comul x)) + g (L.lTensor C (Coalgebra.comul x)) := by
          rw [hg_r, hg_l, Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul,
            TensorProduct.rid_tmul, TensorProduct.lid_tmul, one_smul]
      _ = g (Coalgebra.comul (L x)) := by rw [← map_add, ← hL.comul_apply]
      _ = Coalgebra.counit (R := R) (L x) + 0 := by rw [hg_comul, add_zero]
  exact add_left_cancel hdouble
end Coalgebra

section ConnesKreimer
variable {A : Type*} [Semiring A]
variable (R A) in
/-- Right unit coaction `x ↦ x ⊗ₜ[R] 1` underlying the Connes-Kreimer 1-cocycle condition on an
`R`-algebra `A`. -/
@[expose] noncomputable def connesKreimerRightCoaction [Algebra R A] : A →ₗ[R] A ⊗[R] A :=
  (TensorProduct.mk R A A).flip 1
/-- Evaluation of `connesKreimerRightCoaction R A` at `x : A`. -/
@[simp, grind =] theorem connesKreimerRightCoaction_apply [Algebra R A] (x : A) :
    connesKreimerRightCoaction R A x = x ⊗ₜ[R] 1 := rfl
/-- Classical Connes-Kreimer 1-cocycle condition `Δ(L x) = L x ⊗ 1 + (\mathrm{id}_A ⊗ L)(Δ x)` on
an `R`-bialgebra `A`. -/
def IsConnesKreimerOneCocycle [Bialgebra R A] (L : A →ₗ[R] A) : Prop :=
  Coalgebra.comul ∘ₗ L =
    L.rTensor A ∘ₗ connesKreimerRightCoaction R A + L.lTensor A ∘ₗ Coalgebra.comul
/-- Definitional unfolding of `IsConnesKreimerOneCocycle`. -/
theorem isConnesKreimerOneCocycle_def [Bialgebra R A] (L : A →ₗ[R] A) :
    IsConnesKreimerOneCocycle L ↔
      Coalgebra.comul ∘ₗ L =
        L.rTensor A ∘ₗ connesKreimerRightCoaction R A + L.lTensor A ∘ₗ Coalgebra.comul := Iff.rfl
/-- Pointwise characterization of `IsConnesKreimerOneCocycle`:
`Δ(L x) = L x ⊗ₜ 1 + (\mathrm{id}_A ⊗ L)(Δ x)` for all `x : A`. -/
@[simp, grind =] theorem isConnesKreimerOneCocycle_iff [Bialgebra R A] (L : A →ₗ[R] A) :
    IsConnesKreimerOneCocycle L ↔
      ∀ x : A, Coalgebra.comul (L x) = L x ⊗ₜ[R] 1 + L.lTensor A (Coalgebra.comul x) := by
  rw [isConnesKreimerOneCocycle_def, LinearMap.ext_iff]; simp [connesKreimerRightCoaction_apply]
/-- `IsConnesKreimerOneCocycle L` is the Cartier-Quillen 1-cocycle condition for left coaction
`δ_G = Δ` and right coaction `δ_D(x) = x ⊗ₜ 1`. -/
theorem isConnesKreimerOneCocycle_iff_cartierQuillen [Bialgebra R A] (L : A →ₗ[R] A) :
    IsConnesKreimerOneCocycle L ↔
      IsCartierQuillenOneCocycle (Coalgebra.comul (R := R) (A := A))
        (connesKreimerRightCoaction R A) L := Iff.rfl

/-- Comparison between symmetric and Connes-Kreimer 1-cocycles over cancelative addition: an
endomorphism `L` of an `R`-bialgebra `A` satisfies both conditions if and only if it satisfies the
Connes-Kreimer condition and `(L ⊗ \mathrm{id}_A)(Δ x) = L x ⊗ₜ 1` for every `x : A`. -/
theorem isSymmetricOneCocycle_and_isConnesKreimerOneCocycle_iff {R₀ A₀ : Type*} [CommRing R₀]
    [Ring A₀] [Bialgebra R₀ A₀] (L : A₀ →ₗ[R₀] A₀) :
    IsSymmetricOneCocycle L ∧ IsConnesKreimerOneCocycle L ↔
      IsConnesKreimerOneCocycle L ∧ ∀ x : A₀, L.rTensor A₀ (Coalgebra.comul x) = L x ⊗ₜ[R₀] 1 := by
  rw [isSymmetricOneCocycle_iff, isConnesKreimerOneCocycle_iff]
  refine ⟨fun ⟨hs, hck⟩ ↦ ⟨hck, fun x ↦ add_right_cancel ((hs x).symm.trans (hck x))⟩,
    fun ⟨hck, hr⟩ ↦ ⟨fun x ↦ by rw [hck x, hr x], hck⟩⟩
end ConnesKreimer
end Cocycle

/-! ### Goncharov Rota-Baxter operators on cocommutative Hopf algebras -/

section GoncharovRotaBaxter
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- Ternary Sweedler contraction `H ⊗[R] (H ⊗[R] H) →ₗ[R] H` associated to `B : H →ₗ[R] H` and
`b : H`, sending `a₁ ⊗ₜ (a₂ ⊗ₜ a₃) ↦ a₁ * B a₂ * b * S(B a₃)`. -/
@[expose] noncomputable def goncharovContract (B : H →ₗ[R] H) (b : H) : H ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
  TensorProduct.lift
    { toFun a₁ := TensorProduct.lift
        { toFun a₂ :=
            { toFun a₃ := a₁ * B a₂ * b * HopfAlgebra.antipode R (B a₃)
              map_add' x y := by rw [map_add, map_add, mul_add]
              map_smul' r x := by simp only [map_smul, RingHom.id_apply, mul_smul_comm] }
          map_add' x y := by
            ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
              mul_add, add_mul]
          map_smul' r x := by
            ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
      map_add' x y := TensorProduct.ext' fun u v ↦ by
        simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          add_mul]
      map_smul' r x := TensorProduct.ext' fun u v ↦ by
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_mul_assoc] }
/-- Evaluation of `goncharovContract B b` on a nested pure tensor `a₁ ⊗ₜ (a₂ ⊗ₜ a₃)`. -/
@[simp, grind =] theorem goncharovContract_tmul (B : H →ₗ[R] H) (b a₁ a₂ a₃ : H) :
    goncharovContract B b (a₁ ⊗ₜ[R] (a₂ ⊗ₜ[R] a₃)) =
      a₁ * B a₂ * b * HopfAlgebra.antipode R (B a₃) := rfl

/-- Right-iterated Sweedler sum formula for `goncharovContract B b ((id ⊗ Δ)(Δ a))`. -/
theorem goncharovContract_comul_eq_sum {ι : Type*} {κ : ι → Type*} (B : H →ₗ[R] H) (a b : H)
    (repr : Coalgebra.Repr R a ι) (repr₂ : ∀ i, Coalgebra.Repr R (repr.right i) (κ i)) :
    goncharovContract B b ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul a)) =
      ∑ i ∈ repr.index, ∑ j ∈ (repr₂ i).index,
        repr.left i * B ((repr₂ i).left j) * b *
          HopfAlgebra.antipode R (B ((repr₂ i).right j)) := by
  rw [← repr.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (repr₂ i).eq, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Left-iterated Sweedler sum formula for `goncharovContract B b ((id ⊗ Δ)(Δ a))` via
coassociativity. -/
theorem goncharovContract_comul_eq_sum_left {ι : Type*} {κ : ι → Type*} (B : H →ₗ[R] H) (a b : H)
    (repr : Coalgebra.Repr R a ι) (repr₁ : ∀ i, Coalgebra.Repr R (repr.left i) (κ i)) :
    goncharovContract B b ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul a)) =
      ∑ i ∈ repr.index, ∑ j ∈ (repr₁ i).index,
        (repr₁ i).left j * B ((repr₁ i).right j) * b *
          HopfAlgebra.antipode R (B (repr.right i)) := by
  let repr₂ := fun i ↦ Coalgebra.Repr.arbitrary R (repr.right i)
  rw [goncharovContract_comul_eq_sum B a b repr repr₂]
  have hco := congrArg (goncharovContract B b) (Coalgebra.sum_tmul_tmul_eq repr repr₁ repr₂)
  simp only [map_sum, goncharovContract_tmul] at hco; exact hco.symm
end GoncharovRotaBaxter

/-- Goncharov Rota-Baxter operator predicate on an `R`-Hopf algebra `H`: a coalgebra endomorphism
`B : H →ₗc[R] H` satisfies `B(a) * B(b) = B(∑ a₁ B(a₂) b S(B(a₃)))` for all `a, b`. -/
def IsHopfRotaBaxterOp (R : Type*) {H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (B : H →ₗc[R] H) : Prop :=
  ∀ a b : H,
    B a * B b =
      B (goncharovContract B.toLinearMap b
        ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul a)))

section HopfRotaBaxterDefs
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- Definitional unfolding of `IsHopfRotaBaxterOp`. -/
theorem isHopfRotaBaxterOp_def (B : H →ₗc[R] H) :
    IsHopfRotaBaxterOp R B ↔
      ∀ a b : H, B a * B b = B (goncharovContract B.toLinearMap b
        ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul a))) := Iff.rfl
/-- Pointwise characterization of `IsHopfRotaBaxterOp`. -/
@[simp, grind =] theorem isHopfRotaBaxterOp_iff (B : H →ₗc[R] H) :
    IsHopfRotaBaxterOp R B ↔
      ∀ a b : H, B a * B b = B (goncharovContract B.toLinearMap b
        ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul a))) := Iff.rfl
/-- Sweedler representation characterization of `IsHopfRotaBaxterOp` for any family of coproduct
representations on `H`. -/
theorem isHopfRotaBaxterOp_iff_repr {ι : H → Type*}
    {κ : ∀ a, ι a → Type*} (B : H →ₗc[R] H) (repr : ∀ a, Coalgebra.Repr R a (ι a))
    (repr₂ : ∀ a i, Coalgebra.Repr R ((repr a).right i) (κ a i)) :
    IsHopfRotaBaxterOp R B ↔
      ∀ a b : H,
        B a * B b =
          B (∑ i ∈ (repr a).index, ∑ j ∈ (repr₂ a i).index,
            (repr a).left i * B ((repr₂ a i).left j) * b *
              HopfAlgebra.antipode R (B ((repr₂ a i).right j))) := by
  rw [isHopfRotaBaxterOp_def]; refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  rw [goncharovContract_comul_eq_sum B.toLinearMap a b (repr a) (repr₂ a)]; rfl
/-- Pointwise Sweedler expansion for a Goncharov Rota-Baxter operator `B`. -/
theorem IsHopfRotaBaxterOp.mul_eq_sum {B : H →ₗc[R] H}
    (hB : IsHopfRotaBaxterOp R B) {ι : Type*} {κ : ι → Type*} (a b : H)
    (repr : Coalgebra.Repr R a ι) (repr₂ : ∀ i, Coalgebra.Repr R (repr.right i) (κ i)) :
    B a * B b =
      B (∑ i ∈ repr.index, ∑ j ∈ (repr₂ i).index,
        repr.left i * B ((repr₂ i).left j) * b *
          HopfAlgebra.antipode R (B ((repr₂ i).right j))) := by
  rw [hB a b, goncharovContract_comul_eq_sum B.toLinearMap a b repr repr₂]; rfl
end HopfRotaBaxterDefs

section HopfRotaBaxterCocomm
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]

/-- On any cocommutative `R`-Hopf algebra `H`, the Goncharov contraction for the antipode evaluates
to `b * a`: `∑ a₁ S(a₂) b S(S(a₃)) = b * a`. -/
@[simp] theorem goncharovContract_antipode_comul (a b : H) :
    goncharovContract (HopfAlgebra.antipode R) b
      ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul a)) = b * a := by
  let repr := Coalgebra.Repr.arbitrary R a
  let repr₁ := fun i ↦ Coalgebra.Repr.arbitrary R (repr.left i)
  rw [goncharovContract_comul_eq_sum_left (HopfAlgebra.antipode R) a b repr repr₁]
  have hinterm (i : H × H) :
      (∑ j ∈ (repr₁ i).index,
          (repr₁ i).left j * HopfAlgebra.antipode R ((repr₁ i).right j) * b *
            HopfAlgebra.antipode R (HopfAlgebra.antipode R (repr.right i))) =
        b * (Coalgebra.counit (R := R) (repr.left i) • repr.right i) := by
    rw [HopfAlgebra.antipode_antipode_of_isCocomm, ← Finset.sum_mul, ← Finset.sum_mul,
      HopfAlgebra.sum_mul_antipode_eq_smul (repr₁ i), smul_mul_assoc, one_mul, smul_mul_assoc,
      mul_smul_comm]
  simp_rw [hinterm, ← Finset.mul_sum, Coalgebra.sum_counit_smul repr]

/-- The antipode of any cocommutative `R`-Hopf algebra `H`, bundled as a coalgebra endomorphism via
`HopfAlgebra.antipodeCoalgEquivOfIsCocomm R H`, is a Goncharov Rota-Baxter operator on `H`. -/
theorem isHopfRotaBaxterOp_antipode :
    IsHopfRotaBaxterOp R (HopfAlgebra.antipodeCoalgEquivOfIsCocomm R H).toCoalgHom := by
  intro a b
  have hlin : (HopfAlgebra.antipodeCoalgEquivOfIsCocomm R H).toCoalgHom.toLinearMap =
      HopfAlgebra.antipode R := by ext x; simp
  rw [hlin, goncharovContract_antipode_comul]
  simp [HopfAlgebra.antipode_mul_antidistrib]
end HopfRotaBaxterCocomm

/-! ### Operated monoids and operated algebras -/

/-- An `Ω`-operated monoid is a monoid `M` equipped with a family of unary operators
`op ω : M → M` indexed by `ω : Ω`. -/
class OperatedMonoid (Ω : Type*) (M : Type*) [Monoid M] where
  /-- Action of the operator indexed by `ω : Ω` on `M`. -/
  op : Ω → M → M

/-- Bundled homomorphism of `Ω`-operated monoids: a monoid homomorphism intertwining every unary
operator `OperatedMonoid.op ω`. -/
structure OperatedMonoidHom (Ω M N : Type*) [Monoid M] [Monoid N]
    [OperatedMonoid Ω M] [OperatedMonoid Ω N] extends M →* N where
  /-- Compatibility with each operator `ω : Ω`. -/
  map_op' : ∀ (ω : Ω) (m : M), toFun (OperatedMonoid.op ω m) = OperatedMonoid.op ω (toFun m)

namespace OperatedMonoidHom
variable {Ω M N P Q : Type*} [Monoid M] [Monoid N] [Monoid P] [Monoid Q]
  [OperatedMonoid Ω M] [OperatedMonoid Ω N] [OperatedMonoid Ω P] [OperatedMonoid Ω Q]

/-- `FunLike` instance on `OperatedMonoidHom Ω M N`. -/
instance instFunLike : FunLike (OperatedMonoidHom Ω M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `MonoidHomClass` instance on `OperatedMonoidHom Ω M N`. -/
@[expose] instance instMonoidHomClass : MonoidHomClass (OperatedMonoidHom Ω M N) M N where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
/-- Coercing `f.toMonoidHom` agrees with coercing `f`. -/
@[simp] theorem coe_toMonoidHom (f : OperatedMonoidHom Ω M N) : ⇑f.toMonoidHom = f := rfl
/-- Evaluation of `OperatedMonoidHom.mk`. -/
@[simp] theorem mk_apply (f : M →* N) (hf) (m : M) : (⟨f, hf⟩ : OperatedMonoidHom Ω M N) m = f m :=
  rfl
/-- Pointwise extensionality for `OperatedMonoidHom`. -/
@[ext] theorem ext {f g : OperatedMonoidHom Ω M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h
/-- An `Ω`-operated monoid homomorphism commutes with `OperatedMonoid.op ω`. -/
@[simp, grind =] theorem map_op (f : OperatedMonoidHom Ω M N) (ω : Ω) (m : M) :
    f (OperatedMonoid.op ω m) = OperatedMonoid.op ω (f m) := f.map_op' ω m

variable (Ω M) in
/-- Identity morphism of an `Ω`-operated monoid. -/
@[expose] protected def id : OperatedMonoidHom Ω M M := ⟨MonoidHom.id M, fun _ _ ↦ rfl⟩
/-- Evaluation of `OperatedMonoidHom.id`. -/
@[simp] theorem id_apply (m : M) : OperatedMonoidHom.id Ω M m = m := rfl
/-- Composition of `Ω`-operated monoid homomorphisms. -/
@[expose] def comp (g : OperatedMonoidHom Ω N P) (f : OperatedMonoidHom Ω M N) :
    OperatedMonoidHom Ω M P where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  map_op' ω m := by
    change g (f (OperatedMonoid.op ω m)) = OperatedMonoid.op ω (g (f m))
    rw [f.map_op, g.map_op]
/-- Evaluation of `OperatedMonoidHom.comp`. -/
@[simp] theorem comp_apply (g : OperatedMonoidHom Ω N P) (f : OperatedMonoidHom Ω M N) (m : M) :
    g.comp f m = g (f m) := rfl
/-- Left identity law for `OperatedMonoidHom.comp`. -/
@[simp] theorem id_comp (f : OperatedMonoidHom Ω M N) : (OperatedMonoidHom.id Ω N).comp f = f :=
  ext fun _ ↦ rfl
/-- Right identity law for `OperatedMonoidHom.comp`. -/
@[simp] theorem comp_id (f : OperatedMonoidHom Ω M N) : f.comp (OperatedMonoidHom.id Ω M) = f :=
  ext fun _ ↦ rfl
/-- Associativity of `OperatedMonoidHom.comp`. -/
theorem comp_assoc (h : OperatedMonoidHom Ω P Q) (g : OperatedMonoidHom Ω N P)
    (f : OperatedMonoidHom Ω M N) : (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
end OperatedMonoidHom

/-- An `Ω`-operated unital `R`-algebra is an `R`-algebra `A` equipped with an `Ω`-indexed family of
`R`-linear endomorphisms `op ω : A →ₗ[R] A`. Passing `[Algebra R A]` as a parameter rather than
using `extends` avoids typeclass diamonds with `Bialgebra R A` and `HopfAlgebra R A`. -/
class OperatedAlgebra (R Ω A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] where
  /-- `R`-linear operator indexed by `ω : Ω` on `A`. -/
  op : Ω → A →ₗ[R] A

/-- Underlying `Ω`-operated multiplicative monoid structure of an `Ω`-operated `R`-algebra `A`
(kept as an explicit `@[instance_reducible] def` because `R` does not appear in
`OperatedMonoid Ω A`). -/
@[expose, instance_reducible]
def OperatedAlgebra.toOperatedMonoid (R : Type*) {Ω A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [OperatedAlgebra R Ω A] : OperatedMonoid Ω A where
  op ω a := OperatedAlgebra.op (R := R) ω a
/-- The operator action of `OperatedAlgebra.toOperatedMonoid R` agrees with `OperatedAlgebra.op`. -/
@[simp] theorem OperatedAlgebra.toOperatedMonoid_op (R : Type*) {Ω A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [OperatedAlgebra R Ω A] (ω : Ω) (a : A) :
    @OperatedMonoid.op Ω A _ (OperatedAlgebra.toOperatedMonoid R) ω a =
      OperatedAlgebra.op (R := R) ω a := rfl

/-- Bundled homomorphism of `Ω`-operated `R`-algebras: an `R`-algebra homomorphism intertwining
each linear operator `OperatedAlgebra.op ω`. -/
structure OperatedAlgHom (R Ω A B : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [OperatedAlgebra R Ω A] [OperatedAlgebra R Ω B]
    extends A →ₐ[R] B where
  /-- Compatibility with each operator `ω : Ω`. -/
  map_op' : ∀ (ω : Ω) (a : A),
    toFun (OperatedAlgebra.op (R := R) ω a) = OperatedAlgebra.op (R := R) ω (toFun a)

namespace OperatedAlgHom
variable {R Ω A B C D : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [OperatedAlgebra R Ω A]
  [Semiring B] [Algebra R B] [OperatedAlgebra R Ω B]
  [Semiring C] [Algebra R C] [OperatedAlgebra R Ω C]
  [Semiring D] [Algebra R D] [OperatedAlgebra R Ω D]

/-- `FunLike` instance on `OperatedAlgHom R Ω A B`. -/
instance instFunLike : FunLike (OperatedAlgHom R Ω A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `AlgHomClass` instance on `OperatedAlgHom R Ω A B`. -/
@[expose] instance instAlgHomClass : AlgHomClass (OperatedAlgHom R Ω A B) R A B where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  commutes f := f.commutes'
/-- Coercing `f.toAlgHom` agrees with coercing `f`. -/
@[simp] theorem coe_toAlgHom (f : OperatedAlgHom R Ω A B) : ⇑f.toAlgHom = f := rfl
/-- Evaluation of `OperatedAlgHom.mk`. -/
@[simp] theorem mk_apply (f : A →ₐ[R] B) (hf) (a : A) :
    (⟨f, hf⟩ : OperatedAlgHom R Ω A B) a = f a := rfl
/-- Pointwise extensionality for `OperatedAlgHom`. -/
@[ext] theorem ext {f g : OperatedAlgHom R Ω A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- An `Ω`-operated algebra homomorphism commutes with `OperatedAlgebra.op ω`. -/
@[simp, grind =] theorem map_op (f : OperatedAlgHom R Ω A B) (ω : Ω) (a : A) :
    f (OperatedAlgebra.op (R := R) ω a) = OperatedAlgebra.op (R := R) ω (f a) := f.map_op' ω a

variable (R Ω A) in
/-- Identity morphism of an `Ω`-operated `R`-algebra. -/
@[expose] protected def id : OperatedAlgHom R Ω A A := ⟨AlgHom.id R A, fun _ _ ↦ rfl⟩
/-- Evaluation of `OperatedAlgHom.id`. -/
@[simp] theorem id_apply (a : A) : OperatedAlgHom.id R Ω A a = a := rfl
/-- Composition of `Ω`-operated `R`-algebra homomorphisms. -/
@[expose] def comp (g : OperatedAlgHom R Ω B C) (f : OperatedAlgHom R Ω A B) :
    OperatedAlgHom R Ω A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_op' ω a := by
    change g (f (OperatedAlgebra.op (R := R) ω a)) = OperatedAlgebra.op (R := R) ω (g (f a))
    rw [f.map_op, g.map_op]
/-- Evaluation of `OperatedAlgHom.comp`. -/
@[simp] theorem comp_apply (g : OperatedAlgHom R Ω B C) (f : OperatedAlgHom R Ω A B) (a : A) :
    g.comp f a = g (f a) := rfl
/-- Left identity law for `OperatedAlgHom.comp`. -/
@[simp] theorem id_comp (f : OperatedAlgHom R Ω A B) : (OperatedAlgHom.id R Ω B).comp f = f :=
  ext fun _ ↦ rfl
/-- Right identity law for `OperatedAlgHom.comp`. -/
@[simp] theorem comp_id (f : OperatedAlgHom R Ω A B) : f.comp (OperatedAlgHom.id R Ω A) = f :=
  ext fun _ ↦ rfl
/-- Associativity of `OperatedAlgHom.comp`. -/
theorem comp_assoc (h : OperatedAlgHom R Ω C D) (g : OperatedAlgHom R Ω B C)
    (f : OperatedAlgHom R Ω A B) : (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
end OperatedAlgHom

/-! ### Operated bialgebras, operated Hopf algebras, and cocycle coideals -/

/-- Bundled homomorphism of `Ω`-operated `R`-bialgebras: a bialgebra homomorphism intertwining
every linear operator `OperatedAlgebra.op ω`. Between `Ω`-operated `R`-Hopf algebras, every
`OperatedBialgHom` automatically commutes with the antipode (`OperatedBialgHom.map_antipode`) and
therefore defines an `Ω`-operated Hopf algebra morphism. -/
structure OperatedBialgHom (R Ω H H' : Type*) [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring H'] [Bialgebra R H']
    [OperatedAlgebra R Ω H] [OperatedAlgebra R Ω H'] extends H →ₐc[R] H' where
  /-- Compatibility with each operator `ω : Ω`. -/
  map_op' : ∀ (ω : Ω) (h : H),
    toFun (OperatedAlgebra.op (R := R) ω h) = OperatedAlgebra.op (R := R) ω (toFun h)

namespace OperatedBialgHom
variable {R Ω H H' H'' H''' : Type*} [CommSemiring R]
  [Semiring H] [Bialgebra R H] [OperatedAlgebra R Ω H]
  [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
  [Semiring H''] [Bialgebra R H''] [OperatedAlgebra R Ω H'']
  [Semiring H'''] [Bialgebra R H'''] [OperatedAlgebra R Ω H''']

/-- `FunLike` instance on `OperatedBialgHom R Ω H H'`. -/
instance instFunLike : FunLike (OperatedBialgHom R Ω H H') H H' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `BialgHomClass` instance on `OperatedBialgHom R Ω H H'`. -/
@[expose] instance instBialgHomClass : BialgHomClass (OperatedBialgHom R Ω H H') R H H' where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'
  counit_comp f := f.counit_comp
  map_comp_comul f := f.map_comp_comul
  map_mul f := f.map_mul'
  map_one f := f.map_one'
/-- Coercing `f.toBialgHom` agrees with coercing `f`. -/
@[simp] theorem coe_toBialgHom (f : OperatedBialgHom R Ω H H') : ⇑f.toBialgHom = f := rfl
/-- Evaluation of `OperatedBialgHom.mk`. -/
@[simp] theorem mk_apply (f : H →ₐc[R] H') (hf) (h : H) :
    (⟨f, hf⟩ : OperatedBialgHom R Ω H H') h = f h := rfl
/-- Underlying `Ω`-operated `R`-algebra homomorphism of an `OperatedBialgHom`. -/
@[expose] def toOperatedAlgHom (f : OperatedBialgHom R Ω H H') : OperatedAlgHom R Ω H H' :=
  ⟨f.toBialgHom.toAlgHom, f.map_op'⟩
/-- Coercing `f.toOperatedAlgHom` agrees with coercing `f`. -/
@[simp] theorem coe_toOperatedAlgHom (f : OperatedBialgHom R Ω H H') :
    ⇑f.toOperatedAlgHom = f := rfl
/-- Evaluation of `f.toOperatedAlgHom` agrees with `f`. -/
theorem toOperatedAlgHom_apply (f : OperatedBialgHom R Ω H H') (h : H) :
    f.toOperatedAlgHom h = f h := rfl
/-- Pointwise extensionality for `OperatedBialgHom`. -/
@[ext] theorem ext {f g : OperatedBialgHom R Ω H H'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
/-- An `Ω`-operated bialgebra homomorphism commutes with `OperatedAlgebra.op ω`. -/
@[simp, grind =] theorem map_op (f : OperatedBialgHom R Ω H H') (ω : Ω) (h : H) :
    f (OperatedAlgebra.op (R := R) ω h) = OperatedAlgebra.op (R := R) ω (f h) := f.map_op' ω h
/-- Every `Ω`-operated bialgebra homomorphism between `Ω`-operated Hopf algebras automatically
commutes with the antipodes, hence is an `Ω`-operated Hopf algebra morphism. -/
theorem map_antipode {K K' : Type*} [Semiring K] [HopfAlgebra R K] [OperatedAlgebra R Ω K]
    [Semiring K'] [HopfAlgebra R K'] [OperatedAlgebra R Ω K']
    (f : OperatedBialgHom R Ω K K') (x : K) :
    f (HopfAlgebra.antipode R x) = HopfAlgebra.antipode R (f x) :=
  BialgHomClass.map_antipode f x

variable (R Ω H) in
/-- Identity morphism of an `Ω`-operated `R`-bialgebra. -/
@[expose] protected def id : OperatedBialgHom R Ω H H := ⟨BialgHom.id R H, fun _ _ ↦ rfl⟩
/-- Evaluation of `OperatedBialgHom.id`. -/
@[simp] theorem id_apply (h : H) : OperatedBialgHom.id R Ω H h = h := rfl
/-- Composition of `Ω`-operated `R`-bialgebra homomorphisms. -/
@[expose] def comp (g : OperatedBialgHom R Ω H' H'') (f : OperatedBialgHom R Ω H H') :
    OperatedBialgHom R Ω H H'' where
  toBialgHom := g.toBialgHom.comp f.toBialgHom
  map_op' ω h := by
    change g (f (OperatedAlgebra.op (R := R) ω h)) = OperatedAlgebra.op (R := R) ω (g (f h))
    rw [f.map_op, g.map_op]
/-- Evaluation of `OperatedBialgHom.comp`. -/
@[simp] theorem comp_apply (g : OperatedBialgHom R Ω H' H'') (f : OperatedBialgHom R Ω H H')
    (h : H) : g.comp f h = g (f h) := rfl
/-- Left identity law for `OperatedBialgHom.comp`. -/
@[simp] theorem id_comp (f : OperatedBialgHom R Ω H H') : (OperatedBialgHom.id R Ω H').comp f = f :=
  ext fun _ ↦ rfl
/-- Right identity law for `OperatedBialgHom.comp`. -/
@[simp] theorem comp_id (f : OperatedBialgHom R Ω H H') : f.comp (OperatedBialgHom.id R Ω H) = f :=
  ext fun _ ↦ rfl
/-- Associativity of `OperatedBialgHom.comp`. -/
theorem comp_assoc (k : OperatedBialgHom R Ω H'' H''') (g : OperatedBialgHom R Ω H' H'')
    (f : OperatedBialgHom R Ω H H') : (k.comp g).comp f = k.comp (g.comp f) := ext fun _ ↦ rfl
end OperatedBialgHom

/-- Bundled isomorphism of `Ω`-operated `R`-bialgebras: an `R`-bialgebra equivalence intertwining
every linear operator `OperatedAlgebra.op ω`. -/
structure OperatedBialgEquiv (R Ω H H' : Type*) [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring H'] [Bialgebra R H']
    [OperatedAlgebra R Ω H] [OperatedAlgebra R Ω H'] extends H ≃ₐc[R] H' where
  /-- Compatibility with each operator `ω : Ω`. -/
  map_op' : ∀ (ω : Ω) (h : H),
    toFun (OperatedAlgebra.op (R := R) ω h) = OperatedAlgebra.op (R := R) ω (toFun h)

namespace OperatedBialgEquiv
variable {R Ω H H' H'' : Type*} [CommSemiring R]
  [Semiring H] [Bialgebra R H] [OperatedAlgebra R Ω H]
  [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
  [Semiring H''] [Bialgebra R H''] [OperatedAlgebra R Ω H'']
/-- `EquivLike` instance on `OperatedBialgEquiv R Ω H H'`. -/
instance instEquivLike : EquivLike (OperatedBialgEquiv R Ω H H') H H' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h
/-- `BialgEquivClass` instance on `OperatedBialgEquiv R Ω H H'`. -/
@[expose] instance instBialgEquivClass : BialgEquivClass (OperatedBialgEquiv R Ω H H') R H H' where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'
  counit_comp e := e.counit_comp
  map_comp_comul e := e.map_comp_comul
  map_mul e := e.map_mul'
/-- Underlying `OperatedBialgHom` of an `OperatedBialgEquiv`. -/
@[expose] def toOperatedBialgHom (e : OperatedBialgEquiv R Ω H H') : OperatedBialgHom R Ω H H' :=
  ⟨e.toBialgEquiv.toBialgHom, e.map_op'⟩
/-- Coercing `e.toOperatedBialgHom` agrees with coercing `e`. -/
@[simp] theorem coe_toOperatedBialgHom (e : OperatedBialgEquiv R Ω H H') :
    ⇑e.toOperatedBialgHom = e := rfl
/-- Evaluation of `e.toOperatedBialgHom` agrees with `e`. -/
theorem toOperatedBialgHom_apply (e : OperatedBialgEquiv R Ω H H') (h : H) :
    e.toOperatedBialgHom h = e h := rfl
/-- Coercing `e.toBialgEquiv` agrees with coercing `e`. -/
@[simp] theorem coe_toBialgEquiv (e : OperatedBialgEquiv R Ω H H') : ⇑e.toBialgEquiv = e := rfl
/-- Pointwise extensionality for `OperatedBialgEquiv`. -/
@[ext] theorem ext {e₁ e₂ : OperatedBialgEquiv R Ω H H'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- An `Ω`-operated bialgebra equivalence commutes with `OperatedAlgebra.op ω`. -/
@[simp, grind =] theorem map_op (e : OperatedBialgEquiv R Ω H H') (ω : Ω) (h : H) :
    e (OperatedAlgebra.op (R := R) ω h) = OperatedAlgebra.op (R := R) ω (e h) := e.map_op' ω h

variable (R Ω H) in
/-- Identity isomorphism of an `Ω`-operated `R`-bialgebra. -/
@[expose, refl] def refl : OperatedBialgEquiv R Ω H H := ⟨BialgEquiv.refl R H, fun _ _ ↦ rfl⟩
/-- Evaluation of `OperatedBialgEquiv.refl`. -/
@[simp] theorem refl_apply (h : H) : refl R Ω H h = h := rfl
/-- Inverse of an `Ω`-operated `R`-bialgebra equivalence. -/
@[expose, symm] def symm (e : OperatedBialgEquiv R Ω H H') : OperatedBialgEquiv R Ω H' H where
  toBialgEquiv := e.toBialgEquiv.symm
  map_op' ω y := e.toBialgEquiv.injective <| by
    change e.toBialgEquiv (e.toBialgEquiv.symm (OperatedAlgebra.op (R := R) ω y)) =
      e (OperatedAlgebra.op (R := R) ω (e.toBialgEquiv.symm y))
    rw [BialgEquiv.apply_symm_apply, e.map_op, ← coe_toBialgEquiv, BialgEquiv.apply_symm_apply]
/-- Applying `e` after `e.symm` is the identity. -/
@[simp] theorem apply_symm_apply (e : OperatedBialgEquiv R Ω H H') (y : H') : e (e.symm y) = y :=
  e.toBialgEquiv.apply_symm_apply y
/-- Applying `e.symm` after `e` is the identity. -/
@[simp] theorem symm_apply_apply (e : OperatedBialgEquiv R Ω H H') (x : H) : e.symm (e x) = x :=
  e.toBialgEquiv.symm_apply_apply x
/-- Double inverse of an `OperatedBialgEquiv`. -/
@[simp] theorem symm_symm (e : OperatedBialgEquiv R Ω H H') : e.symm.symm = e := ext fun _ ↦ rfl
/-- Composition of `Ω`-operated `R`-bialgebra equivalences. -/
@[expose, trans] def trans (e₁ : OperatedBialgEquiv R Ω H H')
    (e₂ : OperatedBialgEquiv R Ω H' H'') :
    OperatedBialgEquiv R Ω H H'' where
  toBialgEquiv := e₁.toBialgEquiv.trans e₂.toBialgEquiv
  map_op' ω h := by
    change e₂ (e₁ (OperatedAlgebra.op (R := R) ω h)) = OperatedAlgebra.op (R := R) ω (e₂ (e₁ h))
    rw [e₁.map_op, e₂.map_op]
/-- Evaluation of `OperatedBialgEquiv.trans`. -/
@[simp] theorem trans_apply (e₁ : OperatedBialgEquiv R Ω H H') (e₂ : OperatedBialgEquiv R Ω H' H'')
    (h : H) : e₁.trans e₂ h = e₂ (e₁ h) := rfl
/-- Construct an `OperatedBialgEquiv` from mutually inverse `OperatedBialgHom`s. -/
@[expose] def ofOperatedBialgHom (f : OperatedBialgHom R Ω H H') (g : OperatedBialgHom R Ω H' H)
    (hfg : f.comp g = OperatedBialgHom.id R Ω H')
    (hgf : g.comp f = OperatedBialgHom.id R Ω H) : OperatedBialgEquiv R Ω H H' where
  toBialgEquiv := BialgEquiv.ofBialgHom f.toBialgHom g.toBialgHom
    (BialgHom.ext fun y ↦ OperatedBialgHom.ext_iff.mp hfg y)
    (BialgHom.ext fun x ↦ OperatedBialgHom.ext_iff.mp hgf x)
  map_op' := f.map_op
/-- Forward evaluation of `OperatedBialgEquiv.ofOperatedBialgHom`. -/
@[simp] theorem ofOperatedBialgHom_apply (f : OperatedBialgHom R Ω H H')
    (g : OperatedBialgHom R Ω H' H) (hfg hgf) (x : H) : ofOperatedBialgHom f g hfg hgf x = f x :=
  rfl
/-- Inverse evaluation of `OperatedBialgEquiv.ofOperatedBialgHom`. -/
@[simp] theorem ofOperatedBialgHom_symm_apply (f : OperatedBialgHom R Ω H H')
    (g : OperatedBialgHom R Ω H' H) (hfg hgf) (y : H') :
    (ofOperatedBialgHom f g hfg hgf).symm y = g y := rfl
end OperatedBialgEquiv

/-- An `Ω`-cocycle bialgebra over `R` is an `Ω`-operated `R`-bialgebra `H` in which every operator
`OperatedAlgebra.op ω` (`ω : Ω`) satisfies the symmetric 1-cocycle condition
`Δ ∘ P_ω = (P_ω ⊗ id + id ⊗ P_ω) ∘ Δ`. -/
class IsCocycleBialgebra (R Ω H : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [OperatedAlgebra R Ω H] : Prop where
  /-- Every operator `P_ω` satisfies `IsSymmetricOneCocycle`. -/
  isSymmetric_op : ∀ ω : Ω, IsSymmetricOneCocycle (OperatedAlgebra.op (R := R) (A := H) ω)
/-- Characterization of `IsCocycleBialgebra R Ω H` in terms of `IsSymmetricOneCocycle`. -/
@[grind =] theorem isCocycleBialgebra_iff (R Ω H : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [OperatedAlgebra R Ω H] :
    IsCocycleBialgebra R Ω H ↔
      ∀ ω : Ω, IsSymmetricOneCocycle (OperatedAlgebra.op (R := R) (A := H) ω) :=
  ⟨fun h ↦ h.isSymmetric_op, fun h ↦ ⟨h⟩⟩
/-- Symmetric 1-cocycle comultiplication identity on an `Ω`-cocycle bialgebra:
`Δ(P_ω h) = (P_ω ⊗ id + id ⊗ P_ω)(Δ h)`. -/
@[simp, grind =] theorem comul_op {R Ω H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    [OperatedAlgebra R Ω H] [IsCocycleBialgebra R Ω H] (ω : Ω) (h : H) :
    Coalgebra.comul (R := R) (OperatedAlgebra.op (R := R) ω h) =
      symmetricTensorOp (OperatedAlgebra.op (R := R) ω) (Coalgebra.comul h) :=
  (isSymmetricOneCocycle_iff_comul_eq _).mp (IsCocycleBialgebra.isSymmetric_op (R := R) ω) h
/-- An `Ω`-cocycle Hopf algebra over `R` is an `Ω`-operated `R`-Hopf algebra `H` whose underlying
`Ω`-operated bialgebra satisfies `IsCocycleBialgebra R Ω H`. -/
abbrev IsCocycleHopfAlgebra (R Ω H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [OperatedAlgebra R Ω H] : Prop := IsCocycleBialgebra R Ω H

section OperatedCoideal

/-- A submodule `I` of a coalgebra `C` is a `P`-operated coideal for a single linear operator
`P : C →ₗ[R] C` if `I` is a coideal and `P(I) ⊆ I`. -/
def IsSingleOperatedCoideal {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [CoalgebraStruct R C] (P : C →ₗ[R] C) (I : Submodule R C) : Prop :=
  I.IsCoideal ∧ ∀ x ∈ I, P x ∈ I
/-- Definitional unfolding of `IsSingleOperatedCoideal`. -/
theorem isSingleOperatedCoideal_def {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [CoalgebraStruct R C] (P : C →ₗ[R] C) (I : Submodule R C) :
    IsSingleOperatedCoideal P I ↔ I.IsCoideal ∧ ∀ x ∈ I, P x ∈ I := Iff.rfl
/-- Characterization of `IsSingleOperatedCoideal`. -/
@[simp, grind =] theorem isSingleOperatedCoideal_iff {R C : Type*} [CommRing R] [AddCommGroup C]
    [Module R C] [CoalgebraStruct R C] (P : C →ₗ[R] C) (I : Submodule R C) :
    IsSingleOperatedCoideal P I ↔ I.IsCoideal ∧ ∀ x ∈ I, P x ∈ I := Iff.rfl

/-- A submodule `I` of an `Ω`-operated `R`-bialgebra `H` is an `Ω`-operated coideal if `I` is a
coideal and is invariant under `OperatedAlgebra.op ω` for every `ω : Ω`. -/
def IsOmegaOperatedCoideal (R Ω : Type*) {H : Type*} [CommRing R] [Ring H]
    [Bialgebra R H] [OperatedAlgebra R Ω H] (I : Submodule R H) : Prop :=
  I.IsCoideal ∧ ∀ (ω : Ω), ∀ x ∈ I, OperatedAlgebra.op (R := R) ω x ∈ I
/-- Definitional unfolding of `IsOmegaOperatedCoideal`. -/
theorem isOmegaOperatedCoideal_def (R Ω : Type*) {H : Type*} [CommRing R] [Ring H]
    [Bialgebra R H] [OperatedAlgebra R Ω H] (I : Submodule R H) :
    IsOmegaOperatedCoideal R Ω I ↔
      I.IsCoideal ∧ ∀ (ω : Ω), ∀ x ∈ I, OperatedAlgebra.op (R := R) ω x ∈ I := Iff.rfl
/-- Characterization of `IsOmegaOperatedCoideal`. -/
@[simp, grind =] theorem isOmegaOperatedCoideal_iff (R Ω : Type*) {H : Type*} [CommRing R] [Ring H]
    [Bialgebra R H] [OperatedAlgebra R Ω H] (I : Submodule R H) :
    IsOmegaOperatedCoideal R Ω I ↔
      I.IsCoideal ∧ ∀ (ω : Ω), ∀ x ∈ I, OperatedAlgebra.op (R := R) ω x ∈ I := Iff.rfl

private lemma isCoideal_iSup {R C ι : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [CoalgebraStruct R C] (J : ι → Submodule R C) (hJ : ∀ i, (J i).IsCoideal) :
    (⨆ i, J i).IsCoideal := by
  let S : Submodule R C := ⨆ i, J i
  have hcounit : S ≤ LinearMap.ker (Coalgebra.counit (R := R)) :=
    iSup_le fun i _ hx ↦ (hJ i).counit_eq_zero hx
  have hcomul : S ≤ LinearMap.ker (TensorProduct.map S.mkQ S.mkQ ∘ₗ Coalgebra.comul) := by
    refine iSup_le fun i x hx ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    let q : C ⧸ J i →ₗ[R] C ⧸ S :=
      (J i).liftQ S.mkQ ((le_iSup J i).trans (Submodule.ker_mkQ S).symm.le)
    have hq : q ∘ₗ (J i).mkQ = S.mkQ := (J i).liftQ_mkQ S.mkQ _
    rw [← hq, TensorProduct.map_comp, LinearMap.comp_apply,
      (hJ i).map_mkQ_comul_eq_zero hx, map_zero]
  exact ⟨fun _ hx ↦ hcounit hx, fun _ hx ↦ hcomul hx⟩

variable {R Ω H : Type*} [CommRing R] [Ring H] [Bialgebra R H] [OperatedAlgebra R Ω H]
  [IsCocycleBialgebra R Ω H]

/-- In any `Ω`-cocycle bialgebra `H` over a commutative ring `R`, the counit vanishes on the image
of every operator `P_ω`: `ε(P_ω h) = 0`. -/
@[simp, grind =] theorem counit_op_eq_zero (ω : Ω) (h : H) :
    Coalgebra.counit (R := R) (OperatedAlgebra.op (R := R) ω h) = 0 :=
  (IsCocycleBialgebra.isSymmetric_op (R := R) ω).counit_apply_eq_zero h

/-- In any `Ω`-cocycle bialgebra `H` over a commutative ring `R`, the image `P_ω(H)` of each
operator `P_ω` is a coideal of `H`. -/
theorem isCoideal_range_op (ω : Ω) :
    (LinearMap.range (OperatedAlgebra.op (R := R) (A := H) ω)).IsCoideal := by
  let P : H →ₗ[R] H := OperatedAlgebra.op (R := R) ω
  let I : Submodule R H := LinearMap.range P
  refine ⟨?_, ?_⟩
  · rintro _ ⟨h, rfl⟩; exact counit_op_eq_zero ω h
  · rintro _ ⟨h, rfl⟩
    change TensorProduct.map I.mkQ I.mkQ (Coalgebra.comul (OperatedAlgebra.op (R := R) ω h)) = 0
    rw [comul_op]
    have hvanish (t : H ⊗[R] H) : TensorProduct.map I.mkQ I.mkQ (symmetricTensorOp P t) = 0 := by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        have hu : I.mkQ (P u) = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨u, rfl⟩
        have hv : I.mkQ (P v) = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨v, rfl⟩
        simp [hu, hv]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]
    exact hvanish (Coalgebra.comul h)

/-- For each `ω : Ω` in an `Ω`-cocycle bialgebra `H`, the image `P_ω(H)` is a `P_ω`-operated
coideal (`IsSingleOperatedCoideal`). -/
theorem isSingleOperatedCoideal_range_op (ω : Ω) :
    IsSingleOperatedCoideal (OperatedAlgebra.op (R := R) (A := H) ω)
      (LinearMap.range (OperatedAlgebra.op (R := R) (A := H) ω)) :=
  ⟨isCoideal_range_op ω, fun x _ ↦ ⟨x, rfl⟩⟩

/-- In any `Ω`-cocycle bialgebra `H`, the supremum `⨆ ω : Ω, P_ω(H)` of all operator images is an
`Ω`-operated coideal (`IsOmegaOperatedCoideal`). -/
theorem isOmegaOperatedCoideal_iSup_range_op :
    IsOmegaOperatedCoideal R Ω
      (⨆ ω : Ω, LinearMap.range (OperatedAlgebra.op (R := R) (A := H) ω)) :=
  ⟨isCoideal_iSup _ isCoideal_range_op, fun ω x _ ↦ Submodule.mem_iSup_of_mem ω ⟨x, rfl⟩⟩

/-- When `Ω` is a subsingleton, a single operator image `P_ω(H)` is already an `Ω`-operated
coideal. -/
theorem isOmegaOperatedCoideal_range_op_of_subsingleton [Subsingleton Ω] (ω : Ω) :
    IsOmegaOperatedCoideal R Ω (LinearMap.range (OperatedAlgebra.op (R := R) (A := H) ω)) :=
  ⟨isCoideal_range_op ω, fun ω' x _ ↦ Subsingleton.elim ω' ω ▸ ⟨x, rfl⟩⟩
end OperatedCoideal

/-! ### Non-degenerate instantiations on the polynomial Hopf algebra -/

section PolynomialWitness
open Polynomial

/-- Scalar-weighted Euler operator tag `ω · (X \mathrm{d}/\mathrm{d}X)` indexing symmetric
1-cocycles on `R[X]`. -/
structure EulerOpTag (R : Type*) where
  /-- Scalar weight multiplying the degree-scaling operator on `R[X]`. -/
  weight : R

/-- The degree-scaling Euler `R`-linear operator on `R[X]`, sending
`monomial n r ↦ n • monomial n r`. -/
noncomputable def polynomialEulerOp (R : Type*) [CommSemiring R] : R[X] →ₗ[R] R[X] where
  toFun p := p.sum fun n r ↦ n • monomial n r
  map_add' p q := sum_add_index p q _ (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, smul_add])
  map_smul' c p := by
    rw [RingHom.id_apply, sum_smul_index' p c _ (fun _ ↦ by simp), Polynomial.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp only; rw [map_smul, smul_comm]
/-- Evaluation of `polynomialEulerOp R` on `monomial n r` gives `n • monomial n r`. -/
@[simp] theorem polynomialEulerOp_monomial {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    polynomialEulerOp R (monomial n r) = n • monomial n r :=
  sum_monomial_index r (fun k s ↦ k • monomial k s) (by simp)
/-- Evaluation of `polynomialEulerOp R` on `X^n` gives `n • X^n`. -/
@[simp] theorem polynomialEulerOp_X_pow {R : Type*} [CommSemiring R] (n : ℕ) :
    polynomialEulerOp R ((X : R[X]) ^ n) = n • (X : R[X]) ^ n := by
  rw [X_pow_eq_monomial, polynomialEulerOp_monomial]

/-- `polynomialEulerOp R` satisfies the symmetric 1-cocycle condition on `R[X]`. -/
theorem isSymmetricOneCocycle_polynomialEulerOp (R : Type*) [CommSemiring R] :
    IsSymmetricOneCocycle (polynomialEulerOp R) := by
  rw [isSymmetricOneCocycle_iff_comul_eq]; intro p
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial n r =>
    rw [← smul_X_eq_monomial, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [polynomialEulerOp_X_pow, ← Nat.cast_smul_eq_nsmul R, map_smul, Polynomial.comul_X_pow,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [map_nsmul, symmetricTensorOp_tmul, polynomialEulerOp_X_pow, polynomialEulerOp_X_pow,
      ← Nat.cast_smul_eq_nsmul R ij.1, ← Nat.cast_smul_eq_nsmul R ij.2,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, ← Nat.cast_add,
      Finset.mem_antidiagonal.mp hij, smul_comm]

/-- Canonical `EulerOpTag R`-operated monoid structure on `R[X]`. -/
noncomputable instance instOperatedMonoidPolynomialEuler (R : Type*) [CommSemiring R] :
    OperatedMonoid (EulerOpTag R) R[X] where
  op ω p := ω.weight • polynomialEulerOp R p
/-- Canonical `EulerOpTag R`-operated `R`-algebra structure on `R[X]`. -/
noncomputable instance instOperatedAlgebraPolynomialEuler (R : Type*) [CommSemiring R] :
    OperatedAlgebra R (EulerOpTag R) R[X] where
  op ω := ω.weight • polynomialEulerOp R
/-- Operator evaluation on `R[X]` under `instOperatedAlgebraPolynomialEuler`. -/
@[simp] theorem polynomialEuler_op_apply {R : Type*} [CommSemiring R] (ω : EulerOpTag R)
    (p : R[X]) : OperatedAlgebra.op (R := R) ω p = ω.weight • polynomialEulerOp R p := rfl
/-- `R[X]` with weighted Euler operators is an `EulerOpTag R`-cocycle bialgebra over `R`. -/
instance instIsCocycleBialgebraPolynomialEuler (R : Type*) [CommSemiring R] :
    IsCocycleBialgebra R (EulerOpTag R) R[X] where
  isSymmetric_op ω := (isSymmetricOneCocycle_polynomialEulerOp R).smul ω.weight

/-- Involutive `R`-bialgebra automorphism `X ↦ -X` of `R[X]` over a commutative ring `R`. -/
noncomputable def polynomialNegXBialgEquiv (R : Type*) [CommRing R] : R[X] ≃ₐc[R] R[X] := by
  let f : R[X] →ₐ[R] R[X] := aeval (-X : R[X])
  have hf2 : f.comp f = AlgHom.id R R[X] := algHom_ext (by simp [f])
  let e : R[X] ≃ₐ[R] R[X] := AlgEquiv.ofAlgHom f f hf2 hf2
  refine BialgEquiv.ofAlgEquiv e (algHom_ext (by simp [e, f])) (algHom_ext ?_)
  change (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) (Coalgebra.comul (X : R[X])) =
    Coalgebra.comul (e X)
  have heX : e X = -X := aeval_X (-X)
  rw [Polynomial.comul_X, heX, map_neg, Polynomial.comul_X, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
    show (e.toAlgHom : R[X] → R[X]) X = -X from heX, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_add]
/-- Evaluation of `polynomialNegXBialgEquiv R` at `X` gives `-X`. -/
@[simp] theorem polynomialNegXBialgEquiv_X {R : Type*} [CommRing R] :
    polynomialNegXBialgEquiv R X = -X := aeval_X (-X)

/-- Involutive `EulerOpTag R`-operated bialgebra automorphism `X ↦ -X` of `R[X]`. -/
noncomputable def polynomialNegXOperatedBialgEquiv (R : Type*) [CommRing R] :
    OperatedBialgEquiv R (EulerOpTag R) R[X] R[X] where
  toBialgEquiv := polynomialNegXBialgEquiv R
  map_op' ω p := by
    change polynomialNegXBialgEquiv R (ω.weight • polynomialEulerOp R p) =
      ω.weight • polynomialEulerOp R (polynomialNegXBialgEquiv R p)
    rw [map_smul]; congr 1
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
    | monomial n r =>
      have hnegX : (-X : R[X]) = C (-1) * X := by simp
      have hmon : polynomialNegXBialgEquiv R (monomial n r) = (-1 : R) ^ n • monomial n r := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polynomialNegXBialgEquiv_X,
          show polynomialNegXBialgEquiv R (C r) = C r from by
            rw [← algebraMap_eq]; exact AlgEquivClass.commutes (polynomialNegXBialgEquiv R) r,
          hnegX, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, mul_comm r, C_mul_X_pow_eq_monomial,
          C_mul_X_pow_eq_monomial, ← smul_eq_mul, map_smul]
      rw [polynomialEulerOp_monomial, map_nsmul, hmon, map_smul, polynomialEulerOp_monomial,
        smul_comm]

/-- Joint non-vacuity witness on the infinite-dimensional polynomial Hopf algebra `ℤ[X]`: `ℤ[X]`
is nontrivial, its antipode is a non-identity Goncharov Rota-Baxter operator, `ℤ[X]` is an
`EulerOpTag ℤ`-cocycle Hopf algebra admitting a non-identity `OperatedBialgEquiv`, and the Euler
image `P_1(ℤ[X])` is a nonzero proper operated coideal. -/
theorem polynomial_operated_hopf_witness :
    let _ : HopfAlgebra ℤ ℤ[X] := Bialgebra.hopfAlgebraOfTakeuchiConilpotent ℤ ℤ[X]
    let tag1 : EulerOpTag ℤ := ⟨1⟩
    Nontrivial ℤ[X] ∧
      IsHopfRotaBaxterOp ℤ (HopfAlgebra.antipodeCoalgEquivOfIsCocomm ℤ ℤ[X]).toCoalgHom ∧
      (HopfAlgebra.antipodeCoalgEquivOfIsCocomm ℤ ℤ[X]).toCoalgHom ≠ CoalgHom.id ℤ ℤ[X] ∧
      IsCocycleHopfAlgebra ℤ (EulerOpTag ℤ) ℤ[X] ∧
      polynomialNegXOperatedBialgEquiv ℤ ≠ OperatedBialgEquiv.refl ℤ (EulerOpTag ℤ) ℤ[X] ∧
      LinearMap.range (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) tag1) ≠ ⊥ ∧
      LinearMap.range (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) tag1) ≠ ⊤ ∧
      IsSingleOperatedCoideal (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) tag1)
        (LinearMap.range (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) tag1)) ∧
      IsOmegaOperatedCoideal ℤ (EulerOpTag ℤ)
        (⨆ ω : EulerOpTag ℤ, LinearMap.range (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) ω)) := by
  let _ : HopfAlgebra ℤ ℤ[X] := Bialgebra.hopfAlgebraOfTakeuchiConilpotent ℤ ℤ[X]
  let tag1 : EulerOpTag ℤ := ⟨1⟩
  have hSX : Bialgebra.takeuchiAntipode ℤ ℤ[X] (X : ℤ[X]) = -X :=
    Bialgebra.takeuchiAntipode_of_mem_one (ℬ := Polynomial.monomialSubmodule ℤ)
      (Polynomial.X_mem_monomialSubmodule ℤ)
  have hX_ne_negX : (X : ℤ[X]) ≠ -X := fun h ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_neg] at hc
    omega
  refine ⟨inferInstance, isHopfRotaBaxterOp_antipode, ?_, inferInstance, ?_, ?_, ?_,
    isSingleOperatedCoideal_range_op tag1, isOmegaOperatedCoideal_iSup_range_op⟩
  · intro h; have hc := CoalgHom.congr_fun h X; simp [hSX] at hc; exact hX_ne_negX hc.symm
  · intro h; have hc := OperatedBialgEquiv.ext_iff.mp h X
    change polynomialNegXBialgEquiv ℤ X = X at hc
    rw [polynomialNegXBialgEquiv_X] at hc; exact hX_ne_negX hc.symm
  · intro hbot
    have hmem : (X : ℤ[X]) ∈ LinearMap.range (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) tag1) :=
      ⟨X, by simpa [tag1] using polynomialEulerOp_X_pow (R := ℤ) 1⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact X_ne_zero hmem
  · intro htop
    have hmem : (1 : ℤ[X]) ∈ LinearMap.range (OperatedAlgebra.op (R := ℤ) (A := ℤ[X]) tag1) := by
      rw [htop]; trivial
    have hc := (isCoideal_range_op (R := ℤ) (H := ℤ[X]) tag1).counit_eq_zero hmem
    rw [Bialgebra.counit_one] at hc; exact one_ne_zero hc
end PolynomialWitness
end Papers.arxiv_2508_18658
