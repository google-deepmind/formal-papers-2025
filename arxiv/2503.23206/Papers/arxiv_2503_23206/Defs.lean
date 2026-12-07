module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Relational CSP Games, Quantum Strategies, and Communication Powers

This module formalizes the foundational definitions and basic theorems of Banakh, Ciardo, Kozik,
and Tułowiecki, *Classical Simulation of Quantum CSP Strategies* (`arXiv:2503.23206v1`):

1. **Relational signatures, structures, homomorphisms, CSPs, and cores** (`RelSignature`,
   `RelStructure`, `Hom`, `Homomorphic`, `HomEquivalent`, `CSP`, `IsIso`, `Isomorphic`,
   `Endomorphism`, `IsCore`, `IsCoreOf`, `isIso_of_injective_endomorphism`,
   `exists_isCoreOf_of_finite`, `isCoreOf_iso`).
2. **Classical two-prover CSP strategies without communication** (`IsWinningClassicalDetStrategy`,
   `ClassicalSharedRandomnessStrategy`, `fact_1_classical_strategy_iff_homomorphic`).
3. **Projective measurements, quantum structures $\mathbf{Y}^{\mathbb{H}}$, quantum strategies,
   and functoriality** (`PVM`, `isProjectiveMeasurement_toFinsupp_iff`, `PVM.map`,
   `quantumStructure`, `QuantumStrategy`, `IsWinningQuantumStrategy`, `quantumCSP`,
   `thm_quantum_csp_is_csp`, `hom_to_quantumStructure`, `quantumStructure_map`, `prop_YH_monadic`).
4. **Classical strategies with extra communication and combinatorial powers**
   (`IsWinningAliceToBobStrategy`, `GameAB`, `alicePower`, `alicePower_map`,
   `aliceToBobStrategy_iff_homomorphic_alicePower`, `IsWinningBobToAliceStrategy`, `GameBA`,
   `bobPower`, `bobPower_map`, `bobToAliceStrategy_iff_homomorphic_bobPower`).
5. **Canonical benchmark CSP templates** (`nArySig`, `binarySig`, `ternarySig`, `completeGraph`,
   `directedEdge`, `naeStructure`, `rainbowStructure`, `oneInThreeStructure`).

## Main declarations

- `Papers.arxiv_2503_23206.RelSignature`, `Papers.arxiv_2503_23206.RelStructure`,
  `Papers.arxiv_2503_23206.Hom`, `Papers.arxiv_2503_23206.CSP`,
  `Papers.arxiv_2503_23206.IsCore`, `Papers.arxiv_2503_23206.IsCoreOf`
- `Papers.arxiv_2503_23206.IsWinningClassicalDetStrategy`,
  `Papers.arxiv_2503_23206.fact_1_classical_strategy_iff_homomorphic`
- `Papers.arxiv_2503_23206.PVM`, `Papers.arxiv_2503_23206.quantumStructure`,
  `Papers.arxiv_2503_23206.QuantumStrategy`, `Papers.arxiv_2503_23206.quantumCSP`,
  `Papers.arxiv_2503_23206.thm_quantum_csp_is_csp`, `Papers.arxiv_2503_23206.prop_YH_monadic`
- `Papers.arxiv_2503_23206.IsWinningAliceToBobStrategy`, `Papers.arxiv_2503_23206.GameAB`,
  `Papers.arxiv_2503_23206.alicePower`, `Papers.arxiv_2503_23206.IsWinningBobToAliceStrategy`,
  `Papers.arxiv_2503_23206.GameBA`, `Papers.arxiv_2503_23206.bobPower`
- `Papers.arxiv_2503_23206.completeGraph`, `Papers.arxiv_2503_23206.directedEdge`,
  `Papers.arxiv_2503_23206.naeStructure`, `Papers.arxiv_2503_23206.rainbowStructure`,
  `Papers.arxiv_2503_23206.oneInThreeStructure`

## Source correspondence

- Section 2: `RelSignature`, `RelStructure`, `Hom`, `Homomorphic`,
  `HomEquivalent`, `CSP`
- Section 2.1, Fact 1: `IsWinningClassicalDetStrategy`, `ClassicalSharedRandomnessStrategy`,
  `fact_1_classical_strategy_iff_homomorphic`
- Section 2.2, Equation (1), Theorem 2:
  `PVM`, `quantumStructure`, `QuantumStrategy`, `IsWinningQuantumStrategy`, `quantumCSP`,
  `thm_quantum_csp_is_csp`
- Section 2.3 & Section 3.1, Definition 6, Theorem 7, Lemma 10:
  `IsWinningAliceToBobStrategy`, `GameAB`, `alicePower`, `alicePower_map`,
  `aliceToBobStrategy_iff_homomorphic_alicePower`
- Section 2.4 & Section 3.2, Definition 11, Theorem 12, Lemma 35:
  `IsWinningBobToAliceStrategy`, `GameBA`, `bobPower`, `bobPower_map`,
  `bobToAliceStrategy_iff_homomorphic_bobPower`
- Section 4.1, Proposition 18: `hom_to_quantumStructure`,
  `quantumStructure_map`, `prop_YH_monadic`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Relational Signatures, Structures, Homomorphisms, CSPs, and Cores -/

/-- A relational signature $\sigma$ consists of a type of relation symbols and an arity
$\mathrm{ar}(R) \in \mathbb{N}$ assigned to each symbol $R$. -/
structure RelSignature where
  /-- The type of relation symbols in the signature. -/
  Symbol : Type*
  /-- The arity of each relation symbol. -/
  arity : Symbol → ℕ

/-- A relational $\sigma$-structure $\mathbf{X}$ consists of a domain (carrier) $X$ and a relation
$R^{\mathbf{X}} \subseteq X^{\mathrm{ar}(R)}$ for each symbol $R \in \sigma$. -/
structure RelStructure (σ : RelSignature) where
  /-- The underlying domain (universe) of the relational structure. -/
  Carrier : Type*
  /-- Interpretation of each relation symbol $R \in \sigma$ as a set of $\mathrm{ar}(R)$-tuples. -/
  rel : (R : σ.Symbol) → Set (Fin (σ.arity R) → Carrier)

/-- A homomorphism $f : \mathbf{X} \to \mathbf{Y}$ between $\sigma$-structures is a function
between their carriers that preserves every relation $R \in \sigma$ entrywise. -/
@[ext]
structure Hom {σ : RelSignature} (X Y : RelStructure σ) where
  /-- The underlying function between structure carriers. -/
  toFun : X.Carrier → Y.Carrier
  /-- Entrywise preservation of all relations in $\sigma$. -/
  map_rel' : ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
    x ∈ X.rel R → (toFun ∘ x) ∈ Y.rel R

instance {σ : RelSignature} (X Y : RelStructure σ) :
    CoeFun (Hom X Y) (fun _ => X.Carrier → Y.Carrier) := ⟨Hom.toFun⟩

@[simp] lemma Hom.coe_mk {σ : RelSignature} {X Y : RelStructure σ} (f : X.Carrier → Y.Carrier)
    (hf : ∀ R x, x ∈ X.rel R → (f ∘ x) ∈ Y.rel R) :
    ((⟨f, hf⟩ : Hom X Y) : X.Carrier → Y.Carrier) = f := rfl

/-- A homomorphism maps tuples in $R^{\mathbf{X}}$ to tuples in $R^{\mathbf{Y}}$. -/
lemma Hom.map_rel {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y)
    (R : σ.Symbol) {x : Fin (σ.arity R) → X.Carrier} (hx : x ∈ X.rel R) :
    (f ∘ x) ∈ Y.rel R := f.map_rel' R x hx

/-- The identity homomorphism $\mathrm{id}_{\mathbf{X}} : \mathbf{X} \to \mathbf{X}$. -/
@[expose] def Hom.id {σ : RelSignature} (X : RelStructure σ) : Hom X X where
  toFun := _root_.id
  map_rel' _ _ hx := hx

@[simp] lemma Hom.id_apply {σ : RelSignature} (X : RelStructure σ) (x : X.Carrier) :
    Hom.id X x = x := rfl
@[simp] lemma Hom.coe_id {σ : RelSignature} (X : RelStructure σ) :
    (Hom.id X : X.Carrier → X.Carrier) = _root_.id := rfl

/-- Composition $g \circ f : \mathbf{X} \to \mathbf{Z}$ of homomorphisms. -/
@[expose] def Hom.comp {σ : RelSignature} {X Y Z : RelStructure σ}
    (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  toFun := g.toFun ∘ f.toFun
  map_rel' R x hx := g.map_rel' R (f.toFun ∘ x) (f.map_rel' R x hx)

@[simp] lemma Hom.comp_apply {σ : RelSignature} {X Y Z : RelStructure σ}
    (g : Hom Y Z) (f : Hom X Y) (x : X.Carrier) : g.comp f x = g (f x) := rfl
@[simp] lemma Hom.coe_comp {σ : RelSignature} {X Y Z : RelStructure σ}
    (g : Hom Y Z) (f : Hom X Y) : (g.comp f : X.Carrier → Z.Carrier) = g ∘ f := rfl
@[simp] lemma Hom.id_comp {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) :
    (Hom.id Y).comp f = f := by ext; rfl
@[simp] lemma Hom.comp_id {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) :
    f.comp (Hom.id X) = f := by ext; rfl
lemma Hom.comp_assoc {σ : RelSignature} {W X Y Z : RelStructure σ}
    (h : Hom Y Z) (g : Hom X Y) (f : Hom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Existence of a homomorphism $\mathbf{X} \to \mathbf{Y}$ between $\sigma$-structures. -/
@[expose] def Homomorphic {σ : RelSignature} (X Y : RelStructure σ) : Prop := Nonempty (Hom X Y)

lemma homomorphic_def {σ : RelSignature} (X Y : RelStructure σ) :
    Homomorphic X Y = Nonempty (Hom X Y) := rfl
@[simp, grind =] lemma homomorphic_iff {σ : RelSignature} (X Y : RelStructure σ) :
    Homomorphic X Y ↔ Nonempty (Hom X Y) := Iff.rfl
@[refl] lemma Homomorphic.refl {σ : RelSignature} (X : RelStructure σ) :
    Homomorphic X X := ⟨Hom.id X⟩
lemma Homomorphic.trans {σ : RelSignature} {X Y Z : RelStructure σ}
    (hXY : Homomorphic X Y) (hYZ : Homomorphic Y Z) : Homomorphic X Z := by
  rcases hXY with ⟨f⟩; rcases hYZ with ⟨g⟩; exact ⟨g.comp f⟩

/-- Homomorphic equivalence of $\sigma$-structures: $\mathbf{X} \to \mathbf{Y}$ and
$\mathbf{Y} \to \mathbf{X}$. -/
@[expose] def HomEquivalent {σ : RelSignature} (X Y : RelStructure σ) : Prop :=
  Homomorphic X Y ∧ Homomorphic Y X

lemma homEquivalent_def {σ : RelSignature} (X Y : RelStructure σ) :
    HomEquivalent X Y = (Homomorphic X Y ∧ Homomorphic Y X) := rfl
@[simp, grind =] lemma homEquivalent_iff {σ : RelSignature} (X Y : RelStructure σ) :
    HomEquivalent X Y ↔ Homomorphic X Y ∧ Homomorphic Y X := Iff.rfl
@[refl] lemma HomEquivalent.refl {σ : RelSignature} (X : RelStructure σ) :
    HomEquivalent X X := ⟨Homomorphic.refl X, Homomorphic.refl X⟩
@[symm] lemma HomEquivalent.symm {σ : RelSignature} {X Y : RelStructure σ}
    (h : HomEquivalent X Y) : HomEquivalent Y X := ⟨h.2, h.1⟩
lemma HomEquivalent.trans {σ : RelSignature} {X Y Z : RelStructure σ}
    (hXY : HomEquivalent X Y) (hYZ : HomEquivalent Y Z) :
    HomEquivalent X Z := ⟨hXY.1.trans hYZ.1, hYZ.2.trans hXY.2⟩

/-- The constraint satisfaction problem $\mathrm{CSP}(\mathbf{Y})$ parameterized by a template
$\mathbf{Y}$ is the set of $\sigma$-structures $\mathbf{X}$ with $\mathbf{X} \to \mathbf{Y}$. -/
@[expose]
def CSP {σ : RelSignature} (Y : RelStructure σ) : Set (RelStructure σ) := {X | Homomorphic X Y}

lemma CSP_def {σ : RelSignature} (Y : RelStructure σ) : CSP Y = {X | Homomorphic X Y} := rfl
@[simp, grind =] lemma mem_CSP_iff {σ : RelSignature} (X Y : RelStructure σ) :
    X ∈ CSP Y ↔ Homomorphic X Y := Iff.rfl
lemma CSP_mono {σ : RelSignature} {Y₁ Y₂ : RelStructure σ} (h : Homomorphic Y₁ Y₂) :
    CSP Y₁ ⊆ CSP Y₂ := fun _ hX => hX.trans h
lemma CSP_eq_of_homEquivalent {σ : RelSignature} {Y₁ Y₂ : RelStructure σ}
    (h : HomEquivalent Y₁ Y₂) : CSP Y₁ = CSP Y₂ :=
  Set.Subset.antisymm (CSP_mono h.1) (CSP_mono h.2)

/-- A homomorphism $f : \mathbf{X} \to \mathbf{Y}$ is an isomorphism if it has a two-sided
homomorphism inverse $g : \mathbf{Y} \to \mathbf{X}$. -/
@[expose] def IsIso {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) : Prop :=
  ∃ g : Hom Y X, g.comp f = Hom.id X ∧ f.comp g = Hom.id Y

lemma isIso_def {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) :
    IsIso f = ∃ g : Hom Y X, g.comp f = Hom.id X ∧ f.comp g = Hom.id Y := rfl
@[simp, grind =] lemma isIso_iff {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) :
    IsIso f ↔ ∃ g : Hom Y X, g.comp f = Hom.id X ∧ f.comp g = Hom.id Y := Iff.rfl
lemma IsIso.id {σ : RelSignature} (X : RelStructure σ) :
    IsIso (Hom.id X) := ⟨Hom.id X, Hom.id_comp _, Hom.id_comp _⟩

lemma IsIso.comp {σ : RelSignature} {X Y Z : RelStructure σ}
    {g : Hom Y Z} {f : Hom X Y} (hg : IsIso g) (hf : IsIso f) : IsIso (g.comp f) := by
  rcases hg with ⟨g', hg₁, hg₂⟩; rcases hf with ⟨f', hf₁, hf₂⟩
  refine ⟨f'.comp g', ?_, ?_⟩
  · rw [Hom.comp_assoc, ← Hom.comp_assoc g' g f, hg₁, Hom.id_comp, hf₁]
  · rw [Hom.comp_assoc, ← Hom.comp_assoc f f' g', hf₂, Hom.id_comp, hg₂]

lemma IsIso.injective {σ : RelSignature} {X Y : RelStructure σ} {f : Hom X Y}
    (hf : IsIso f) : Function.Injective f := by
  rcases hf with ⟨g, hgf, _⟩; intro x₁ x₂ h
  have h1 : g.comp f x₁ = g.comp f x₂ := by simp [h]
  simpa [hgf] using h1

lemma IsIso.surjective {σ : RelSignature} {X Y : RelStructure σ} {f : Hom X Y}
    (hf : IsIso f) : Function.Surjective f := by
  rcases hf with ⟨g, _, hfg⟩; intro y
  have h1 : f.comp g y = Hom.id Y y := by rw [hfg]
  exact ⟨g y, by simpa using h1⟩

lemma IsIso.bijective {σ : RelSignature} {X Y : RelStructure σ} {f : Hom X Y}
    (hf : IsIso f) : Function.Bijective f := ⟨hf.injective, hf.surjective⟩

lemma IsIso.rel_iff {σ : RelSignature} {X Y : RelStructure σ} {f : Hom X Y}
    (hf : IsIso f) (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier) :
    (f ∘ x) ∈ Y.rel R ↔ x ∈ X.rel R := by
  refine ⟨fun h => ?_, f.map_rel R⟩; rcases hf with ⟨g, hgf, _⟩
  have hgx : g ∘ (f ∘ x) = x := funext fun i => by
    have h1 : g.comp f (x i) = Hom.id X (x i) := by rw [hgf]
    simpa using h1
  rw [← hgx]; exact g.map_rel R h

/-- A bijective homomorphism that strongly reflects and preserves relations is an isomorphism. -/
lemma isIso_of_bijective_of_rel_iff {σ : RelSignature} {X Y : RelStructure σ}
    (f : Hom X Y) (hbij : Function.Bijective f)
    (hrel : ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
      (f ∘ x) ∈ Y.rel R ↔ x ∈ X.rel R) : IsIso f := by
  let e := Equiv.ofBijective f hbij
  refine ⟨⟨e.symm, fun R y hy => ?_⟩, ?_, ?_⟩
  · rw [← hrel R (e.symm ∘ y)]
    have heq : f ∘ (e.symm ∘ y) = y := funext fun i => e.apply_symm_apply (y i)
    rwa [heq]
  · ext x; exact e.symm_apply_apply x
  · ext y; exact e.apply_symm_apply y

/-- Two $\sigma$-structures are isomorphic if there exists an isomorphism between them. -/
@[expose] def Isomorphic {σ : RelSignature} (X Y : RelStructure σ) : Prop := ∃ f : Hom X Y, IsIso f

lemma isomorphic_def {σ : RelSignature} (X Y : RelStructure σ) :
    Isomorphic X Y = ∃ f : Hom X Y, IsIso f := rfl
@[simp, grind =] lemma isomorphic_iff {σ : RelSignature} (X Y : RelStructure σ) :
    Isomorphic X Y ↔ ∃ f : Hom X Y, IsIso f := Iff.rfl
@[refl] lemma Isomorphic.refl {σ : RelSignature} (X : RelStructure σ) :
    Isomorphic X X := ⟨Hom.id X, IsIso.id X⟩
@[symm] lemma Isomorphic.symm {σ : RelSignature} {X Y : RelStructure σ}
    (h : Isomorphic X Y) : Isomorphic Y X := by
  rcases h with ⟨f, g, hgf, hfg⟩; exact ⟨g, f, hfg, hgf⟩
lemma Isomorphic.trans {σ : RelSignature} {X Y Z : RelStructure σ}
    (hXY : Isomorphic X Y) (hYZ : Isomorphic Y Z) : Isomorphic X Z := by
  rcases hXY with ⟨f, hf⟩; rcases hYZ with ⟨g, hg⟩; exact ⟨g.comp f, hg.comp hf⟩
lemma Isomorphic.homEquivalent {σ : RelSignature} {X Y : RelStructure σ}
    (h : Isomorphic X Y) : HomEquivalent X Y := by
  rcases h with ⟨f, g, _, _⟩; exact ⟨⟨f⟩, ⟨g⟩⟩

/-- An endomorphism of a $\sigma$-structure $\mathbf{X}$ is a homomorphism
$\mathbf{X} \to \mathbf{X}$. -/
abbrev Endomorphism {σ : RelSignature} (X : RelStructure σ) : Type _ := Hom X X

/-- Predicate asserting that a map $f : X \to X$ defines an endomorphism of $\mathbf{X}$. -/
@[expose]
def IsEndomorphism {σ : RelSignature} (X : RelStructure σ) (f : X.Carrier → X.Carrier) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R → (f ∘ x) ∈ X.rel R

@[simp, grind =] lemma isEndomorphism_iff {σ : RelSignature} (X : RelStructure σ)
    (f : X.Carrier → X.Carrier) :
    IsEndomorphism X f ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R → (f ∘ x) ∈ X.rel R :=
  Iff.rfl

/-- A $\sigma$-structure $\mathbf{X}$ is a core if every endomorphism of $\mathbf{X}$ is an
isomorphism (automorphism). -/
@[expose] def IsCore {σ : RelSignature} (X : RelStructure σ) : Prop := ∀ f : Hom X X, IsIso f

lemma isCore_def {σ : RelSignature} (X : RelStructure σ) : IsCore X = ∀ f : Hom X X, IsIso f := rfl
@[simp, grind =] lemma isCore_iff {σ : RelSignature} (X : RelStructure σ) :
    IsCore X ↔ ∀ f : Hom X X, IsIso f := Iff.rfl

/-- A $\sigma$-structure $\mathbf{C}$ is a core of $\mathbf{X}$ if $\mathbf{C}$ is a core and
$\mathbf{C}$ is homomorphically equivalent to $\mathbf{X}$. -/
@[expose]
def IsCoreOf {σ : RelSignature} (C X : RelStructure σ) : Prop := IsCore C ∧ HomEquivalent C X

lemma isCoreOf_def {σ : RelSignature} (C X : RelStructure σ) :
    IsCoreOf C X = (IsCore C ∧ HomEquivalent C X) := rfl
@[simp, grind =] lemma isCoreOf_iff {σ : RelSignature} (C X : RelStructure σ) :
    IsCoreOf C X ↔ IsCore C ∧ HomEquivalent C X := Iff.rfl

/-- On a structure with a finite carrier, any injective endomorphism that strongly reflects and
preserves relations is an isomorphism. -/
theorem isIso_of_injective_of_rel_iff {σ : RelSignature} {X : RelStructure σ}
    [Finite X.Carrier] (f : Hom X X) (hinj : Function.Injective f)
    (hrel : ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
      (f ∘ x) ∈ X.rel R ↔ x ∈ X.rel R) : IsIso f :=
  isIso_of_bijective_of_rel_iff f (Finite.injective_iff_bijective.mp hinj) hrel

/-- On a structure with a finite carrier, every injective endomorphism is an isomorphism. -/
theorem isIso_of_injective_endomorphism {σ : RelSignature} {X : RelStructure σ}
    [Finite X.Carrier] (f : Hom X X) (hinj : Function.Injective f) : IsIso f := by
  refine isIso_of_injective_of_rel_iff f hinj fun R x => ⟨fun hx => ?_, f.map_rel R⟩
  let G : (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → X.Carrier) := fun z => f ∘ z
  have hG_inj : Function.Injective G := fun z₁ z₂ h => funext fun i => hinj (congr_fun h i)
  have hG_iter : ∀ (m : ℕ) (z : Fin (σ.arity R) → X.Carrier),
      z ∈ X.rel R → (G^[m]) z ∈ X.rel R := by
    intro m; induction m with
    | zero => intro z hz; exact hz
    | succ m ih => intro z hz; rw [Function.iterate_succ_apply']; exact f.map_rel R (ih z hz)
  obtain ⟨m, n, hmn, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (G^[k]) x)
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hEq' : (G^[m]) x = (G^[m]) ((G^[k + 1]) x) := by
      simpa [add_assoc, Function.iterate_add_apply] using hEq
    have hx_eq : x = (G^[k]) (G x) := by
      have h1 := hG_inj.iterate m hEq'; rwa [Function.iterate_succ_apply] at h1
    rw [hx_eq]; exact hG_iter k (G x) hx
  · exact (hmn rfl).elim
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hEq' : (G^[n]) ((G^[k + 1]) x) = (G^[n]) x := by
      simpa [add_assoc, Function.iterate_add_apply] using hEq
    have hx_eq : x = (G^[k]) (G x) := by
      have h1 := (hG_inj.iterate n hEq').symm; rwa [Function.iterate_succ_apply] at h1
    rw [hx_eq]; exact hG_iter k (G x) hx

/-- Induced substructure of $\mathbf{X}$ on a subset $S \subseteq X$. -/
@[expose] def RelStructure.induce {σ : RelSignature} (X : RelStructure σ) (S : Set X.Carrier) :
    RelStructure σ where
  Carrier := ↥S
  rel R := {x : Fin (σ.arity R) → ↥S | (Subtype.val ∘ x) ∈ X.rel R}
instance {σ : RelSignature} (X : RelStructure σ) (S : Set X.Carrier) [Fintype S] :
    Fintype (X.induce S).Carrier := ‹Fintype S›
/-- Canonical inclusion homomorphism from an induced substructure $\mathbf{X}|_S$ into
$\mathbf{X}$. -/
@[expose]
def RelStructure.induceInclusion {σ : RelSignature} (X : RelStructure σ) (S : Set X.Carrier) :
    Hom (X.induce S) X := ⟨Subtype.val, fun _ _ hx => hx⟩

/-- Every finite relational structure admits a core (realized as a minimal homomorphically
equivalent induced substructure). -/
theorem exists_isCoreOf_of_finite.{u, v} {σ : RelSignature.{v}} (X : RelStructure.{u, v} σ)
    [Finite X.Carrier] :
    ∃ (C : RelStructure.{u, v} σ) (_ : Fintype C.Carrier), IsCoreOf C X := by
  classical
  cases nonempty_fintype X.Carrier
  let P : ℕ → Prop := fun n =>
    ∃ S : Finset X.Carrier, S.card = n ∧ Homomorphic X (X.induce (S : Set X.Carrier))
  have hP_univ : P (Finset.univ : Finset X.Carrier).card :=
    ⟨Finset.univ, rfl,
      ⟨⟨fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩, fun _ _ hx => hx⟩⟩⟩
  have hEx : ∃ n, P n := ⟨Finset.univ.card, hP_univ⟩
  obtain ⟨S₀, hcard₀, ⟨r₀⟩⟩ := Nat.find_spec hEx
  let C : RelStructure.{u, v} σ := X.induce (S₀ : Set X.Carrier)
  refine ⟨C, inferInstance, ⟨?_, ⟨⟨X.induceInclusion (S₀ : Set X.Carrier)⟩, ⟨r₀⟩⟩⟩⟩
  intro f; refine isIso_of_injective_endomorphism f ?_
  rw [Finite.injective_iff_surjective]; by_contra hnot_surj
  let S₁ : Finset X.Carrier := Finset.univ.image (fun z : C.Carrier => (f z).1)
  have hS₁_sub : S₁ ⊆ S₀ := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact (f z).2
  have hS₁_ssub : S₁ ⊂ S₀ := by
    rw [Finset.ssubset_iff_of_subset hS₁_sub]
    obtain ⟨y, hy⟩ := not_forall.mp hnot_surj
    refine ⟨y.1, y.2, fun hy_in => ?_⟩
    rcases Finset.mem_image.mp hy_in with ⟨z, _, hz⟩; exact hy ⟨z, Subtype.ext hz⟩
  have hcard_lt : S₁.card < Nat.find hEx := hcard₀ ▸ Finset.card_lt_card hS₁_ssub
  have hHom₁ : Homomorphic X (X.induce (S₁ : Set X.Carrier)) := by
    let g : Hom C (X.induce (S₁ : Set X.Carrier)) :=
      { toFun := fun z => ⟨(f z).1, Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩)⟩
        map_rel' := fun R x hx => f.map_rel R hx }
    exact ⟨g.comp r₀⟩
  exact Nat.find_min hEx hcard_lt ⟨S₁, rfl, hHom₁⟩

/-- Any two homomorphically equivalent cores are isomorphic. -/
theorem isCore_iso_of_homEquivalent {σ : RelSignature} {C₁ C₂ : RelStructure σ}
    (hC₁ : IsCore C₁) (hC₂ : IsCore C₂) (heq : HomEquivalent C₁ C₂) :
    Isomorphic C₁ C₂ := by
  rcases heq with ⟨⟨f⟩, ⟨g⟩⟩
  obtain ⟨u, hu₁, _⟩ := hC₁ (g.comp f); obtain ⟨v, _, hv₂⟩ := hC₂ (f.comp g)
  let l : Hom C₂ C₁ := u.comp g; let r : Hom C₂ C₁ := g.comp v
  have hlf : l.comp f = Hom.id C₁ := by dsimp [l]; rw [Hom.comp_assoc, hu₁]
  have hfr : f.comp r = Hom.id C₂ := by dsimp [r]; rw [← Hom.comp_assoc, hv₂]
  have hlr : l = r := by
    calc
      l = l.comp (Hom.id C₂) := (Hom.comp_id l).symm
      _ = l.comp (f.comp r) := by rw [hfr]
      _ = (l.comp f).comp r := (Hom.comp_assoc l f r).symm
      _ = (Hom.id C₁).comp r := by rw [hlf]
      _ = r := Hom.id_comp r
  exact ⟨f, l, hlf, hlr ▸ hfr⟩

/-- The core of a relational structure $\mathbf{X}$ is unique up to isomorphism. -/
theorem isCoreOf_iso {σ : RelSignature} {C₁ C₂ X : RelStructure σ}
    (h₁ : IsCoreOf C₁ X) (h₂ : IsCoreOf C₂ X) : Isomorphic C₁ C₂ :=
  isCore_iso_of_homEquivalent h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)

/-! ## Section 2: Classical Two-Prover Strategies without Communication (Section 2.1) -/

/-- A deterministic classical strategy $(f_A, f_B)$ for the $\mathbf{X}, \mathbf{Y}$ game without
communication consists of a variable-assignment map $f_A : X \to Y$ and a constraint-tuple
assignment family $f_B : \prod_{R \in \sigma} (X^{\mathrm{ar}(R)} \to Y^{\mathrm{ar}(R)})$. It is
winning (perfect) if for every $R \in \sigma$ and every constraint tuple
$\mathbf{x} \in R^{\mathbf{X}}$, $f_B(R, \mathbf{x}) \in R^{\mathbf{Y}}$ (plausibility) and
$f_A(x_i) = f_B(R, \mathbf{x})_i$ for all $i \in [\mathrm{ar}(R)]$ (consistency). -/
@[expose] def IsWinningClassicalDetStrategy {σ : RelSignature} (X Y : RelStructure σ)
    (fA : X.Carrier → Y.Carrier)
    (fB : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier)) :
    Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
    x ∈ X.rel R → fB R x ∈ Y.rel R ∧ ∀ i : Fin (σ.arity R), fA (x i) = fB R x i

lemma isWinningClassicalDetStrategy_def {σ : RelSignature} (X Y : RelStructure σ)
    (fA : X.Carrier → Y.Carrier)
    (fB : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier)) :
    IsWinningClassicalDetStrategy X Y fA fB =
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
        x ∈ X.rel R → fB R x ∈ Y.rel R ∧ ∀ i : Fin (σ.arity R), fA (x i) = fB R x i := rfl

@[simp, grind =]
lemma isWinningClassicalDetStrategy_iff {σ : RelSignature} (X Y : RelStructure σ)
    (fA : X.Carrier → Y.Carrier)
    (fB : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier)) :
    IsWinningClassicalDetStrategy X Y fA fB ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
        x ∈ X.rel R → fB R x ∈ Y.rel R ∧ ∀ i : Fin (σ.arity R), fA (x i) = fB R x i := Iff.rfl

/-- Equivalence between perfect deterministic classical strategies for the
$\mathbf{X}, \mathbf{Y}$ game and homomorphisms $\mathbf{X} \to \mathbf{Y}$. -/
theorem fact_1_classical_strategy_iff_homomorphic {σ : RelSignature}
    (X Y : RelStructure σ) :
    (∃ fA fB, IsWinningClassicalDetStrategy X Y fA fB) ↔ Homomorphic X Y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨fA, fB, hwin⟩; refine ⟨⟨fA, fun R x hx => ?_⟩⟩
    obtain ⟨hrel, hcons⟩ := hwin R x hx
    have heq : fA ∘ x = fB R x := funext hcons; rwa [heq]
  · rintro ⟨f⟩; exact ⟨f, fun _ x => f ∘ x, fun R x hx => ⟨f.map_rel R hx, fun _ => rfl⟩⟩

/-- A shared-randomness classical strategy for the $\mathbf{X}, \mathbf{Y}$ game consists of a
sample space $\Omega$ with a nonempty active support $S \subseteq \Omega$ and $\Omega$-indexed
deterministic response maps $(f_A(\omega), f_B(\omega))$. -/
structure ClassicalSharedRandomnessStrategy {σ : RelSignature} (X Y : RelStructure σ) where
  /-- The shared-randomness sample space. -/
  Ω : Type*
  /-- The active support of the shared randomness distribution. -/
  support : Set Ω
  /-- Nonemptiness of the active support. -/
  support_nonempty : support.Nonempty
  /-- Variable-assignment strategy family indexed by $\omega \in \Omega$. -/
  fA : Ω → X.Carrier → Y.Carrier
  /-- Constraint-tuple strategy family indexed by $\omega \in \Omega$. -/
  fB : Ω → (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier)

/-- A shared-randomness classical strategy wins with probability $1$ if every sample point
$\omega$ in its active support yields a winning deterministic classical strategy. -/
@[expose] def ClassicalSharedRandomnessStrategy.IsWinning {σ : RelSignature} {X Y : RelStructure σ}
    (S : ClassicalSharedRandomnessStrategy X Y) : Prop :=
  ∀ ω ∈ S.support, IsWinningClassicalDetStrategy X Y (S.fA ω) (S.fB ω)

@[simp, grind =]
lemma ClassicalSharedRandomnessStrategy.isWinning_iff {σ : RelSignature} {X Y : RelStructure σ}
    (S : ClassicalSharedRandomnessStrategy X Y) :
    S.IsWinning ↔ ∀ ω ∈ S.support, IsWinningClassicalDetStrategy X Y (S.fA ω) (S.fB ω) := Iff.rfl

/-- A winning shared-randomness classical strategy exists if and only if a winning deterministic
classical strategy exists. -/
theorem exists_winningClassicalSharedRandomnessStrategy_iff_det {σ : RelSignature}
    (X Y : RelStructure σ) :
    (∃ S : ClassicalSharedRandomnessStrategy X Y, S.IsWinning) ↔
      (∃ fA fB, IsWinningClassicalDetStrategy X Y fA fB) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS⟩; obtain ⟨ω₀, hω₀⟩ := S.support_nonempty; exact ⟨S.fA ω₀, S.fB ω₀, hS ω₀ hω₀⟩
  · rintro ⟨fA, fB, hwin⟩
    exact ⟨⟨ULift Unit, Set.univ, Set.univ_nonempty, fun _ => fA, fun _ => fB⟩, fun _ _ => hwin⟩

/-- A winning shared-randomness classical strategy exists if and only if
$\mathbf{X} \to \mathbf{Y}$. -/
theorem exists_winningClassicalSharedRandomnessStrategy_iff_homomorphic {σ : RelSignature}
    (X Y : RelStructure σ) :
    (∃ S : ClassicalSharedRandomnessStrategy X Y, S.IsWinning) ↔ Homomorphic X Y :=
  (exists_winningClassicalSharedRandomnessStrategy_iff_det X Y).trans
    (fact_1_classical_strategy_iff_homomorphic X Y)

/-! ## Section 3: Projective Measurements (`PVM`), Quantum Structures $\mathbf{Y}^{\mathbb{H}}$,
    and Quantum Strategies -/

section StarProjectionLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Two self-adjoint projections $P, Q$ satisfy $P Q = 0$ if and only if
$\langle P v, Q v \rangle_{\mathbb{C}} = 0$ for all $v \in H$. -/
theorem isStarProjection_mul_eq_zero_iff_inner_eq_zero {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ ∀ v : H, ⟪P v, Q v⟫_ℂ = 0 := by
  have hPsym : P.IsSymmetric :=
    (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP).isPositive.isSymmetric
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · have hv : P (Q v) = 0 := DFunLike.congr_fun h v
    rw [hPsym v (Q v), hv, inner_zero_right]
  · ext x
    have hQx : Q (Q x) = Q x := DFunLike.congr_fun hQ.isIdempotentElem.eq x
    have hPPx : P (P (Q x)) = P (Q x) := DFunLike.congr_fun hP.isIdempotentElem.eq (Q x)
    have h0 : ⟪P (Q x), P (Q x)⟫_ℂ = 0 := by
      calc
        ⟪P (Q x), P (Q x)⟫_ℂ = ⟪P (P (Q x)), Q x⟫_ℂ := (hPsym (P (Q x)) (Q x)).symm
        _ = ⟪P (Q x), Q x⟫_ℂ := by rw [hPPx]
        _ = ⟪P (Q x), Q (Q x)⟫_ℂ := by rw [hQx]
        _ = 0 := h (Q x)
    exact inner_self_eq_zero.mp h0

/-- Two self-adjoint projections $P, Q$ satisfy $P Q = 0$ if and only if $Q P = 0$. -/
theorem isStarProjection_mul_eq_zero_comm {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P * Q = 0 ↔ Q * P = 0 := by
  have h1 : ∀ A B : H →ₗ[ℂ] H, IsStarProjection A → IsStarProjection B →
      A * B = 0 → B * A = 0 := fun A B hA hB hAB => by
    calc
      B * A = star B * star A := by rw [hB.isSelfAdjoint.star_eq, hA.isSelfAdjoint.star_eq]
      _ = star (A * B) := (star_mul A B).symm
      _ = 0 := by rw [hAB, star_zero]
  exact ⟨h1 P Q hP hQ, h1 Q P hQ hP⟩

/-- For a self-adjoint projection $P : H \to_{\mathbb{C}} H$ and vector $v \in H$,
$\langle v, P v \rangle_{\mathbb{C}} = (\|P v\| : \mathbb{C})^2$. -/
lemma isStarProjection_inner_apply_eq_norm_sq {P : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (v : H) : ⟪v, P v⟫_ℂ = (‖P v‖ : ℂ) ^ 2 := by
  have hPsym : P.IsSymmetric :=
    (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP).isPositive.isSymmetric
  calc
    ⟪v, P v⟫_ℂ = ⟪v, (P * P) v⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    _ = ⟪P v, P v⟫_ℂ := (hPsym v (P v)).symm
    _ = (‖P v‖ : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; rfl

/-- The trace of a self-adjoint projection $P : H \to_{\mathbb{C}} H$ vanishes if and only if
$P = 0$. -/
theorem isStarProjection_trace_eq_zero_iff {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    LinearMap.trace ℂ H P = 0 ↔ P = 0 := by
  refine ⟨fun htr => ?_, fun h0 => by simp [h0]⟩
  let b := stdOrthonormalBasis ℂ H; rw [LinearMap.trace_eq_sum_inner P b] at htr
  have hre : ∑ i, ‖P (b i)‖ ^ 2 = 0 := by
    have hsum : (∑ i, ⟪b i, P (b i)⟫_ℂ).re = 0 := by rw [htr, Complex.zero_re]
    rw [Complex.re_sum] at hsum; convert hsum using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [isStarProjection_inner_apply_eq_norm_sq hP (b i)]; norm_cast
  have hall : ∀ i, P (b i) = 0 := fun i =>
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖P (b j)‖).mp hre i
        (Finset.mem_univ i)))
  exact b.toBasis.ext fun i => by simp [hall i]

/-- For two self-adjoint projections $P, Q : H \to_{\mathbb{C}} H$, $\mathrm{Tr}(P Q) = 0$ if and
only if $P Q = 0$. -/
theorem isStarProjection_trace_mul_eq_zero_iff {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    LinearMap.trace ℂ H (P * Q) = 0 ↔ P * Q = 0 := by
  refine ⟨fun htr => ?_, fun h0 => by simp [h0]⟩
  have hQsym : Q.IsSymmetric :=
    (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hQ).isPositive.isSymmetric
  have htr' : LinearMap.trace ℂ H (Q * (P * Q)) = 0 := by
    calc
      LinearMap.trace ℂ H (Q * (P * Q)) = LinearMap.trace ℂ H ((P * Q) * Q) :=
        LinearMap.trace_mul_comm ℂ Q (P * Q)
      _ = LinearMap.trace ℂ H (P * (Q * Q)) := by rw [mul_assoc]
      _ = LinearMap.trace ℂ H (P * Q) := by rw [hQ.isIdempotentElem.eq]
      _ = 0 := htr
  let b := stdOrthonormalBasis ℂ H; rw [LinearMap.trace_eq_sum_inner (Q * (P * Q)) b] at htr'
  have hre : ∑ i, ‖P (Q (b i))‖ ^ 2 = 0 := by
    have hsum : (∑ i, ⟪b i, (Q * (P * Q)) (b i)⟫_ℂ).re = 0 := by rw [htr', Complex.zero_re]
    rw [Complex.re_sum] at hsum; convert hsum using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ⟪b i, (Q * (P * Q)) (b i)⟫_ℂ = (‖P (Q (b i))‖ : ℂ) ^ 2 := by
      calc
        ⟪b i, (Q * (P * Q)) (b i)⟫_ℂ = ⟪Q (b i), P (Q (b i))⟫_ℂ :=
          (hQsym (b i) ((P * Q) (b i))).symm
        _ = (‖P (Q (b i))‖ : ℂ) ^ 2 := isStarProjection_inner_apply_eq_norm_sq hP (Q (b i))
    rw [hinner]; norm_cast
  have hall : ∀ i, (P * Q) (b i) = 0 := fun i =>
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖P (Q (b j))‖).mp hre i
        (Finset.mem_univ i)))
  exact b.toBasis.ext fun i => by simp [hall i]

end StarProjectionLemmas

/-- A projection-valued measurement $\mathcal{E} \in \mathrm{PVM}_{\mathbb{H}}(U)$ on a
finite-dimensional complex Hilbert space $H$ with finite outcome set $U$ is a family of mutually
orthogonal self-adjoint projections $\{E_u\}_{u \in U}$ summing to the identity operator $1$. -/
@[ext]
structure PVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (U : Type*) [Fintype U] where
  /-- The projector family indexed by outcomes $u \in U$. -/
  E : U → (H →ₗ[ℂ] H)
  /-- Each outcome operator $E_u$ is a self-adjoint projection. -/
  isStarProjection : ∀ u : U, IsStarProjection (E u)
  /-- Distinct outcomes have mutually orthogonal projectors: $E_u E_v = 0$ for $u \neq v$. -/
  mul_eq_zero : ∀ ⦃u v : U⦄, u ≠ v → E u * E v = 0
  /-- The projectors sum over $U$ to the identity operator. -/
  sum_eq_one : ∑ u : U, E u = 1

section PVMBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {U : Type*} [Fintype U]

/-- Bridge theorem: on a finite outcome type $U$, a family $E : U \to (H \to_{\mathbb{C}} H)$
corresponds to a `QuantumInformation.IsProjectiveMeasurement` via `Finsupp.equivFunOnFinite.symm`
if and only if it satisfies the `PVM` axioms. -/
theorem isProjectiveMeasurement_toFinsupp_iff (E : U → (H →ₗ[ℂ] H)) :
    QuantumInformation.IsProjectiveMeasurement (Finsupp.equivFunOnFinite.symm E) ↔
      (∀ u : U, IsStarProjection (E u)) ∧
        (∀ ⦃u v : U⦄, u ≠ v → E u * E v = 0) ∧ (∑ u : U, E u = 1) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  have hsum : (Finsupp.equivFunOnFinite.symm E).sum (fun _ T => T) = ∑ u : U, E u := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
  rw [hsum]; rfl

/-- View a `PVM H U` as a finitely supported operator family `U →₀ (H →ₗ[ℂ] H)`. -/
@[expose] noncomputable def PVM.toFinsupp (P : PVM H U) : U →₀ (H →ₗ[ℂ] H) :=
  Finsupp.equivFunOnFinite.symm P.E
@[simp] lemma PVM.toFinsupp_apply (P : PVM H U) (u : U) : P.toFinsupp u = P.E u := rfl

/-- Every `PVM H U` satisfies `QuantumInformation.IsProjectiveMeasurement` via `PVM.toFinsupp`. -/
theorem PVM.isProjectiveMeasurement_toFinsupp (P : PVM H U) :
    QuantumInformation.IsProjectiveMeasurement P.toFinsupp :=
  (isProjectiveMeasurement_toFinsupp_iff P.E).mpr
    ⟨P.isStarProjection, P.mul_eq_zero, P.sum_eq_one⟩

/-- Construct a `PVM H U` from a `QuantumInformation.IsProjectiveMeasurement` on a finite type. -/
@[expose] def PVM.ofIsProjectiveMeasurement {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) : PVM H U where
  E := P
  isStarProjection := hP.isStarProjection
  mul_eq_zero _ _ huv := hP.mul_eq_zero_of_ne huv
  sum_eq_one := hP.sum_univ_eq_one

end PVMBridge

namespace PVM

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {U : Type*} [Fintype U] (P : PVM H U)

/-- Each projector $E_u$ of a PVM is self-adjoint (`IsSelfAdjoint`). -/
lemma isSelfAdjoint (u : U) : IsSelfAdjoint (P.E u) := (P.isStarProjection u).isSelfAdjoint

/-- Each projector $E_u$ of a PVM is idempotent ($E_u E_u = E_u$). -/
@[simp] lemma mul_self (u : U) : P.E u * P.E u = P.E u :=
  (P.isStarProjection u).isIdempotentElem.eq

/-- Multiplication of projectors from the same PVM: $E_u E_v = \delta_{u,v} E_u$. -/
lemma mul_eq_ite [DecidableEq U] (u v : U) :
    P.E u * P.E v = if u = v then P.E u else 0 := by
  split_ifs with h
  · subst h; exact P.mul_self u
  · exact P.mul_eq_zero h

/-- Any two projectors from the same PVM commute. -/
lemma commute (u v : U) : Commute (P.E u) (P.E v) := by
  classical
  rw [Commute, SemiconjBy, P.mul_eq_ite, P.mul_eq_ite]
  split_ifs with h₁ h₂ h₂
  · subst h₁; rfl
  · exact (h₂ h₁.symm).elim
  · exact (h₁ h₂.symm).elim
  · rfl

/-- Each projector $E_u$ of a PVM is a positive operator (`LinearMap.IsPositive`). -/
lemma isPositive (u : U) : (P.E u).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (P.isStarProjection u)).isPositive

/-- Each projector $E_u$ of a PVM is symmetric (`LinearMap.IsSymmetric`). -/
lemma isSymmetric (u : U) : (P.E u).IsSymmetric := (P.isPositive u).isSymmetric

/-- Nonnegativity of the norm $\|E_u \psi\| \ge 0$. -/
lemma norm_apply_nonneg (u : U) (ψ : H) : 0 ≤ ‖P.E u ψ‖ := norm_nonneg _

/-- For every outcome $u$ and vector $\psi \in H$,
$\langle \psi, E_u \psi \rangle_{\mathbb{C}} = \langle E_u \psi, E_u \psi \rangle_{\mathbb{C}}$. -/
lemma inner_apply_self (u : U) (ψ : H) : ⟪ψ, P.E u ψ⟫_ℂ = ⟪P.E u ψ, P.E u ψ⟫_ℂ :=
  P.isProjectiveMeasurement_toFinsupp.inner_apply_self u ψ

/-- For every outcome $u$ and vector $\psi \in H$,
$\langle \psi, E_u \psi \rangle_{\mathbb{C}} = (\|E_u \psi\| : \mathbb{C})^2$. -/
lemma inner_apply_eq_norm_sq (u : U) (ψ : H) : ⟪ψ, P.E u ψ⟫_ℂ = (‖P.E u ψ‖ : ℂ) ^ 2 :=
  P.isProjectiveMeasurement_toFinsupp.inner_apply_eq_norm_sq u ψ

/-- Pythagorean decomposition across a PVM: $\sum_{u \in U} \|E_u \psi\|^2 = \|\psi\|^2$. -/
lemma sum_norm_sq_eq (ψ : H) : ∑ u : U, ‖P.E u ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h1 : ⟪ψ, (∑ u : U, P.E u) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by rw [P.sum_eq_one]; rfl
  rw [LinearMap.sum_apply, inner_sum, inner_self_eq_norm_sq_to_K] at h1
  simp only [P.inner_apply_eq_norm_sq] at h1
  exact Complex.ofReal_injective (by push_cast; exact h1)

/-- On a nontrivial Hilbert space $H$, every PVM has at least one nonzero projector. -/
theorem exists_ne_zero [Nontrivial H] : ∃ u : U, P.E u ≠ 0 := by
  by_contra h; push Not at h
  have hsum : ∑ u : U, P.E u = 0 := Finset.sum_eq_zero fun u _ => h u
  rw [P.sum_eq_one] at hsum; exact one_ne_zero hsum

/-- Product of two filtered sums of projectors from the same PVM equals the sum over the
conjunction of the filters. -/
theorem sum_filter_mul_sum_filter (p q : U → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ u with p u, P.E u) * (∑ v with q v, P.E v) = ∑ u with p u ∧ q u, P.E u := by
  classical
  rw [Finset.sum_mul]
  have h1 : ∀ u ∈ Finset.univ.filter p,
      P.E u * (∑ v with q v, P.E v) = if q u then P.E u else 0 := by
    intro u _; rw [Finset.mul_sum]; split_ifs with hqu
    · rw [Finset.sum_eq_single u]
      · exact P.mul_self u
      · intro v _ hvu; exact P.mul_eq_zero hvu.symm
      · intro hu_not; exact (hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hqu⟩)).elim
    · refine Finset.sum_eq_zero fun v hv => P.mul_eq_zero ?_
      rintro rfl; exact hqu (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_filter]

/-- Ordered product of $r$ filtered sums of projectors from a single PVM equals the sum over the
simultaneous conjunction of all $r$ filters. -/
theorem list_ofFn_prod_sum_filter {r : ℕ} (p : Fin r → U → Prop) [∀ i, DecidablePred (p i)] :
    (List.ofFn (fun i : Fin r => ∑ u with p i u, P.E u)).prod =
      ∑ u with (∀ i : Fin r, p i u), P.E u := by
  induction r with
  | zero => simp [P.sum_eq_one]
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => p i.succ), P.sum_filter_mul_sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl); ext u; simp [Fin.forall_fin_succ]

end Basic

/-- The deterministic point-mass PVM concentrated at a single outcome $u_0 \in U$, with
$E_{u_0} = 1$ and $E_u = 0$ for $u \neq u_0$. -/
@[expose] def single (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {U : Type*} [Fintype U] [DecidableEq U] (u₀ : U) : PVM H U where
  E u := if u = u₀ then 1 else 0
  isStarProjection u := by split_ifs <;> simp
  mul_eq_zero u v huv := by split_ifs with hu hv <;> subst_vars <;> simp at huv ⊢
  sum_eq_one := by simp

@[simp] lemma single_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {U : Type*} [Fintype U] [DecidableEq U] (u₀ u : U) :
    (PVM.single H u₀).E u = if u = u₀ then 1 else 0 := rfl

section Map

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {U : Type*} [Fintype U]

/-- Pushforward $f_*(\mathcal{E}) \in \mathrm{PVM}_{\mathbb{H}}(V)$ of a PVM
$\mathcal{E} \in \mathrm{PVM}_{\mathbb{H}}(U)$ along a map $f : U \to V$, defined by
$(f_*(\mathcal{E}))_v = \sum_{u \in U : f(u) = v} E_u$. -/
@[expose] def map {V : Type*} [Fintype V] [DecidableEq V] (f : U → V) (P : PVM H U) : PVM H V where
  E v := ∑ u : U with f u = v, P.E u
  isStarProjection v := by
    rw [isStarProjection_iff]; refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, P.sum_filter_mul_sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl); ext u; simp
    · rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun u _ => P.isSelfAdjoint u
  mul_eq_zero v₁ v₂ hv := by
    rw [P.sum_filter_mul_sum_filter]; refine Finset.sum_eq_zero fun u hu => ?_
    rcases (Finset.mem_filter.mp hu).2 with ⟨h₁, h₂⟩; exact (hv (h₁.symm.trans h₂)).elim
  sum_eq_one :=
    (Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (f u)) P.E).trans P.sum_eq_one

@[simp] lemma map_apply {V : Type*} [Fintype V] [DecidableEq V]
    (f : U → V) (P : PVM H U) (v : V) : (P.map f).E v = ∑ u : U with f u = v, P.E u := rfl
@[simp] lemma map_id [DecidableEq U] (P : PVM H U) : P.map _root_.id = P := by
  apply PVM.ext; funext u; rw [map_apply, Finset.sum_filter]; simp

lemma map_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (g : V → W) (f : U → V) (P : PVM H U) : (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply PVM.ext; funext w; simp only [map_apply, Function.comp_apply]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext u; simp
  · intro v₁ _ v₂ _ hv₁₂
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
    exact hv₁₂ ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)

lemma map_single {V : Type*} [DecidableEq U] [Fintype V] [DecidableEq V]
    (f : U → V) (u₀ : U) : (PVM.single H u₀).map f = PVM.single H (f u₀) := by
  apply PVM.ext; funext v; simp only [map_apply, single_apply, ← Finset.sum_filter]
  split_ifs with hv
  · subst hv; rw [Finset.sum_eq_single u₀]
    · intro u hu₁ hu₂; exact (hu₂ (Finset.mem_filter.mp hu₁).2).elim
    · intro hu₀
      exact (hu₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩, rfl⟩)).elim
  · refine Finset.sum_eq_zero fun u hu => ?_
    rcases Finset.mem_filter.mp hu with ⟨hu₁, rfl⟩
    exact (hv (Finset.mem_filter.mp hu₁).2.symm).elim

end Map

end PVM

/-- The quantum structure $\mathbf{Y}^{\mathbb{H}}$ associated with a finite $\sigma$-structure
$\mathbf{Y}$ and a finite-dimensional complex Hilbert space $H$. Its carrier is
$\mathrm{PVM}_{\mathbb{H}}(Y)$, and a tuple $(\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)})$ belongs
to $R^{\mathbf{Y}^{\mathbb{H}}}$ if and only if there exists a joint PVM
$\mathcal{F} \in \mathrm{PVM}_{\mathbb{H}}(Y^r)$ supported on $R^{\mathbf{Y}}$ whose marginals are
$\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)}$:
$$E^{(i)}_y = \sum_{\substack{\mathbf{y} \in R^{\mathbf{Y}} \\ y_i = y}} F_{\mathbf{y}}.$$ -/
@[expose] def quantumStructure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] : RelStructure σ where
  Carrier := PVM H Y.Carrier
  rel R := { E_tuple : Fin (σ.arity R) → PVM H Y.Carrier |
    ∃ F : PVM H (Fin (σ.arity R) → Y.Carrier),
      (∀ y, y ∉ Y.rel R → F.E y = 0) ∧
      (∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
        (E_tuple i).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.E z) }

@[simp] lemma quantumStructure_carrier (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    (quantumStructure H Y).Carrier = PVM H Y.Carrier := rfl

section QuantumStructureLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

@[simp, grind =]
lemma mem_quantumStructure_rel_iff {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] (R : σ.Symbol)
    (E_tuple : Fin (σ.arity R) → (quantumStructure H Y).Carrier) :
    E_tuple ∈ (quantumStructure H Y).rel R ↔
      ∃ F : PVM H (Fin (σ.arity R) → Y.Carrier),
        (∀ y, y ∉ Y.rel R → F.E y = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
          (E_tuple i).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.E z) := Iff.rfl

/-- Reformulation of `mem_quantumStructure_rel_iff` in terms of marginal pushforwards
`E_tuple i = F.map (fun z => z i)`. -/
lemma mem_quantumStructure_rel_iff_map {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] (R : σ.Symbol)
    (E_tuple : Fin (σ.arity R) → (quantumStructure H Y).Carrier) :
    E_tuple ∈ (quantumStructure H Y).rel R ↔
      ∃ F : PVM H (Fin (σ.arity R) → Y.Carrier),
        (∀ y, y ∉ Y.rel R → F.E y = 0) ∧
        (∀ i : Fin (σ.arity R), E_tuple i = F.map (fun z => z i)) := by
  rw [mem_quantumStructure_rel_iff]
  refine exists_congr fun F => and_congr_right fun _ => ?_
  refine ⟨fun h i => PVM.ext (funext (h i)), fun h i y => ?_⟩
  rw [h i, PVM.map_apply]

/-- For any tuple $(\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)}) \in R^{\mathbf{Y}^{\mathbb{H}}}$,
all projectors $E^{(i)}_{y_1}$ and $E^{(j)}_{y_2}$ commute. -/
theorem quantumStructure_rel_commute {σ : RelSignature} {Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] {R : σ.Symbol}
    {E_tuple : Fin (σ.arity R) → PVM H Y.Carrier}
    (hE : E_tuple ∈ (quantumStructure H Y).rel R)
    (i j : Fin (σ.arity R)) (y₁ y₂ : Y.Carrier) :
    Commute ((E_tuple i).E y₁) ((E_tuple j).E y₂) := by
  rcases hE with ⟨F, _, hmarg⟩
  rw [Commute, SemiconjBy, hmarg i y₁, hmarg j y₂, F.sum_filter_mul_sum_filter,
    F.sum_filter_mul_sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl); ext z; simp [and_comm]

/-- For any tuple $(\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)}) \in R^{\mathbf{Y}^{\mathbb{H}}}$
witnessed by $\mathcal{F} \in \mathrm{PVM}_{\mathbb{H}}(Y^r)$, the ordered product
$E^{(1)}_{y_1} \cdots E^{(r)}_{y_r}$ equals $F_{\mathbf{y}}$ for every $\mathbf{y} \in Y^r$. -/
theorem quantumStructure_rel_list_prod_eq {σ : RelSignature} {Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] {R : σ.Symbol}
    {E_tuple : Fin (σ.arity R) → PVM H Y.Carrier}
    {F : PVM H (Fin (σ.arity R) → Y.Carrier)}
    (hmarg : ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
      (E_tuple i).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.E z)
    (y : Fin (σ.arity R) → Y.Carrier) :
    (List.ofFn (fun i : Fin (σ.arity R) => (E_tuple i).E (y i))).prod = F.E y := by
  classical
  have hfn : (fun i : Fin (σ.arity R) => (E_tuple i).E (y i)) =
      (fun i : Fin (σ.arity R) => ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y i, F.E z) :=
    funext fun i => hmarg i (y i)
  rw [hfn, F.list_ofFn_prod_sum_filter (fun i z => z i = y i), Finset.sum_eq_single y]
  · intro z hz hzy; exact (hzy (funext (Finset.mem_filter.mp hz).2)).elim
  · intro hy; exact (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun _ => rfl⟩)).elim

/-- For any tuple $(\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)}) \in R^{\mathbf{Y}^{\mathbb{H}}}$
and any $\mathbf{y} \notin R^{\mathbf{Y}}$, the ordered product
$E^{(1)}_{y_1} \cdots E^{(r)}_{y_r}$ vanishes. -/
theorem quantumStructure_rel_list_prod_eq_zero {σ : RelSignature} {Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] {R : σ.Symbol}
    {E_tuple : Fin (σ.arity R) → PVM H Y.Carrier}
    (hE : E_tuple ∈ (quantumStructure H Y).rel R)
    {y : Fin (σ.arity R) → Y.Carrier} (hy : y ∉ Y.rel R) :
    (List.ofFn (fun i : Fin (σ.arity R) => (E_tuple i).E (y i))).prod = 0 := by
  rcases hE with ⟨F, hsupp, hmarg⟩
  rw [quantumStructure_rel_list_prod_eq hmarg y, hsupp y hy]

/-- Ordered product of a $2$-element `List.ofFn`. -/
private lemma list_ofFn_prod_fin_two {M : Type*} [Monoid M] (f : Fin 2 → M) :
    (List.ofFn f).prod = f 0 * f 1 := by simp [List.ofFn_succ]

/-- Algebraic lemma connecting pairwise orthogonality $E_y F_{\mathbf{y}} = 0$ ($y_i \neq y$) to
the marginal sum identity $E_y = \sum_{\mathbf{y} : y_i = y} F_{\mathbf{y}}$ for any two PVMs
$\mathcal{E} \in \mathrm{PVM}_{\mathbb{H}}(Y)$ and
$\mathcal{F} \in \mathrm{PVM}_{\mathbb{H}}(Y^r)$. -/
theorem pvm_mul_eq_zero_iff_eq_sum_filter {Y : Type*} [Fintype Y] [DecidableEq Y]
    {r : ℕ} (E : PVM H Y) (F : PVM H (Fin r → Y)) (i : Fin r) :
    (∀ (y : Y) (z : Fin r → Y), z i ≠ y → E.E y * F.E z = 0) ↔
      (∀ y : Y, E.E y = ∑ z : Fin r → Y with z i = y, F.E z) := by
  refine ⟨fun horth => ?_, fun hsum y z hzy => ?_⟩
  · have hFz : ∀ z : Fin r → Y, E.E (z i) * F.E z = F.E z := by
      intro z; have h1 : (∑ y : Y, E.E y) * F.E z = F.E z := by rw [E.sum_eq_one, one_mul]
      rw [Finset.sum_mul, Finset.sum_eq_single (z i)] at h1
      · exact h1
      · intro y _ hyz; exact horth y z hyz.symm
      · intro hnot; exact (hnot (Finset.mem_univ (z i))).elim
    intro y
    calc
      E.E y = E.E y * (∑ z : Fin r → Y, F.E z) := by rw [F.sum_eq_one, mul_one]
      _ = ∑ z : Fin r → Y, E.E y * F.E z := Finset.mul_sum _ _ _
      _ = ∑ z : Fin r → Y with z i = y, F.E z := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin r → Y => z i = y)]
        have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin r → Y => ¬z i = y),
            E.E y * F.E z = 0 :=
          Finset.sum_eq_zero fun z hz => horth y z (Finset.mem_filter.mp hz).2
        rw [hzero, add_zero]; refine Finset.sum_congr rfl fun z hz => ?_
        have hzi : z i = y := (Finset.mem_filter.mp hz).2; rw [← hzi, hFz z]
  · rw [hsum y, Finset.sum_mul]
    refine Finset.sum_eq_zero fun w hw => F.mul_eq_zero ?_
    rintro rfl; exact hzy (Finset.mem_filter.mp hw).2

end QuantumStructureLemmas

/-- A quantum strategy for the $\mathbf{X}, \mathbf{Y}$ game over a finite-dimensional complex
Hilbert space $H$ assigns a PVM $\mathcal{B}^{(x)} \in \mathrm{PVM}_{\mathbb{H}}(Y)$ to each
variable $x \in X$ and a PVM
$\mathcal{A}^{(R, \mathbf{x})} \in \mathrm{PVM}_{\mathbb{H}}(Y^{\mathrm{ar}(R)})$ to each symbol
$R \in \sigma$ and tuple $\mathbf{x} \in X^{\mathrm{ar}(R)}$. -/
structure QuantumStrategy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] where
  /-- Variable measurements $\mathcal{B}^{(x)} \in \mathrm{PVM}_{\mathbb{H}}(Y)$. -/
  B : X.Carrier → PVM H Y.Carrier
  /-- Constraint-tuple measurements
  $\mathcal{A}^{(R, \mathbf{x})} \in \mathrm{PVM}_{\mathbb{H}}(Y^{\mathrm{ar}(R)})$. -/
  A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → PVM H (Fin (σ.arity R) → Y.Carrier)

/-- A quantum strategy over $H$ is winning (perfect) on the maximally entangled state if for every
$R \in \sigma$ and $\mathbf{x} \in R^{\mathbf{X}}$, every invalid outcome tuple
$\mathbf{y} \notin R^{\mathbf{Y}}$ has zero Born-rule trace weight
$\mathrm{Tr}(A^{(R, \mathbf{x})}_{\mathbf{y}}) = 0$ and every inconsistent outcome pair
$(\mathbf{y}, y)$ with $y_i \neq y$ has zero joint Born-rule trace correlation
$\mathrm{Tr}(B^{(x_i)}_y A^{(R, \mathbf{x})}_{\mathbf{y}}) = 0$. -/
@[expose] def QuantumStrategy.IsWinning {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] (S : QuantumStrategy H X Y) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
    (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R →
      LinearMap.trace ℂ H ((S.A R x).E y) = 0) ∧
    (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
      z i ≠ y → LinearMap.trace ℂ H (((S.B (x i)).E y) * ((S.A R x).E z)) = 0)

/-- Predicate form of `QuantumStrategy.IsWinning` on the measurement families $(B, A)$. -/
@[expose] def IsWinningQuantumStrategy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (X Y : RelStructure σ) [Fintype Y.Carrier]
    (B : X.Carrier → PVM H Y.Carrier)
    (A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → PVM H (Fin (σ.arity R) → Y.Carrier)) :
    Prop := (QuantumStrategy.mk B A).IsWinning

@[simp, grind =]
lemma isWinningQuantumStrategy_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] (B : X.Carrier → PVM H Y.Carrier)
    (A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → PVM H (Fin (σ.arity R) → Y.Carrier)) :
    IsWinningQuantumStrategy H X Y B A ↔ (QuantumStrategy.mk B A).IsWinning := Iff.rfl

/-- The quantum CSP $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y})$ is the set of $\sigma$-structures
$\mathbf{X}$ admitting a perfect quantum strategy over $H$ for the $\mathbf{X}, \mathbf{Y}$
game. -/
@[expose] def quantumCSP (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] : Set (RelStructure σ) :=
  {X | ∃ S : QuantumStrategy H X Y, S.IsWinning}

@[simp, grind =]
lemma mem_quantumCSP_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (X Y : RelStructure σ) [Fintype Y.Carrier] :
    X ∈ quantumCSP H Y ↔ ∃ S : QuantumStrategy H X Y, S.IsWinning := Iff.rfl

section QuantumCSPTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Characterization of a winning quantum strategy in terms of support on $R^{\mathbf{Y}}$ and the
marginal identity $B^{(x_i)}_y = \sum_{\mathbf{z} : z_i = y} A^{(R, \mathbf{x})}_{\mathbf{z}}$. -/
theorem QuantumStrategy.isWinning_iff_eq_sum {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] (S : QuantumStrategy H X Y) :
    S.IsWinning ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R → (S.A R x).E y = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
          (S.B (x i)).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R x).E z) := by
  refine forall_congr' fun R => forall_congr' fun x => imp_congr_right fun _ => ?_
  refine and_congr ?_ ?_
  · refine forall_congr' fun y => imp_congr_right fun _ => ?_
    exact isStarProjection_trace_eq_zero_iff ((S.A R x).isStarProjection y)
  · refine forall_congr' fun i => ?_
    rw [← pvm_mul_eq_zero_iff_eq_sum_filter (S.B (x i)) (S.A R x) i]
    refine forall_congr' fun y => forall_congr' fun z => imp_congr_right fun _ => ?_
    exact isStarProjection_trace_mul_eq_zero_iff
      ((S.B (x i)).isStarProjection y) ((S.A R x).isStarProjection z)

private noncomputable def defaultTuplePVM {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    (B : X.Carrier → PVM H Y.Carrier) (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier) :
    PVM H (Fin (σ.arity R) → Y.Carrier) := by
  classical
  by_cases hne : Nonempty (Fin (σ.arity R) → Y.Carrier)
  · exact PVM.single H (Classical.choice hne)
  · have hpos : 0 < σ.arity R := by
      by_contra h0; have hr : σ.arity R = 0 := Nat.eq_zero_of_not_pos h0
      exact hne ⟨fun i => Fin.elim0 (hr ▸ i)⟩
    have hY_empty : IsEmpty Y.Carrier := by
      by_contra hY; rw [not_isEmpty_iff] at hY; exact hne ⟨fun _ => Classical.choice hY⟩
    have h1_eq_0 : (0 : H →ₗ[ℂ] H) = 1 := by
      have hsum := (B (x ⟨0, hpos⟩)).sum_eq_one
      have h0 : ∑ u : Y.Carrier, (B (x ⟨0, hpos⟩)).E u = 0 :=
        Finset.sum_eq_zero fun u _ => (IsEmpty.false u).elim
      exact h0.symm.trans hsum
    exact ⟨fun _ => 0, fun _ => by simp, fun _ _ _ => by simp,
      Finset.sum_const_zero.trans h1_eq_0⟩

/-- An instance $\mathbf{X}$ admits a winning quantum strategy over $H$ for
$\mathrm{CSP}(\mathbf{Y})$ if and only if $\mathbf{X} \to \mathbf{Y}^{\mathbb{H}}$. -/
theorem thm_quantum_csp_is_csp {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    (∃ S : QuantumStrategy H X Y, S.IsWinning) ↔
      Homomorphic X (quantumStructure H Y) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS⟩; rw [QuantumStrategy.isWinning_iff_eq_sum] at hS
    exact ⟨⟨S.B, fun R x hx => ⟨S.A R x, (hS R x hx).1, (hS R x hx).2⟩⟩⟩
  · rintro ⟨f⟩
    let B : X.Carrier → PVM H Y.Carrier := f.toFun
    let A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) →
        PVM H (Fin (σ.arity R) → Y.Carrier) := fun R x =>
      if hx : x ∈ X.rel R then Classical.choose (f.map_rel R hx) else defaultTuplePVM B R x
    refine ⟨⟨B, A⟩, (QuantumStrategy.isWinning_iff_eq_sum _).mpr fun R x hx => ?_⟩
    dsimp [A]; split_ifs; exact Classical.choose_spec (f.map_rel R hx)

/-- Set-level equality
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\mathbb{H}})$ for any finite
$\sigma$-structure $\mathbf{Y}$ and finite-dimensional complex Hilbert space $H$. -/
theorem quantumCSP_eq_CSP_quantumStructure {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    quantumCSP H Y = CSP (quantumStructure H Y) := by
  ext X; exact thm_quantum_csp_is_csp X Y

end QuantumCSPTheorems

/-- Canonical embedding homomorphism $\mathbf{Y} \to \mathbf{Y}^{\mathbb{H}}$ sending each vertex
$y \in Y$ to the deterministic point-mass measurement `PVM.single H y`. -/
@[expose] def hom_to_quantumStructure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    Hom Y (quantumStructure H Y) where
  toFun y := PVM.single H y
  map_rel' R y_tuple hy := by
    rw [mem_quantumStructure_rel_iff_map]
    refine ⟨PVM.single H y_tuple, fun z hz => ?_, fun i => ?_⟩
    · have hne : z ≠ y_tuple := fun h => hz (h ▸ hy); simp [hne]
    · exact (PVM.map_single (fun z : Fin (σ.arity R) → Y.Carrier => z i) y_tuple).symm

/-- Every finite $\sigma$-structure $\mathbf{Y}$ maps homomorphically into its quantum structure
$\mathbf{Y}^{\mathbb{H}}$. -/
theorem homomorphic_to_quantumStructure (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    Homomorphic Y (quantumStructure H Y) := ⟨hom_to_quantumStructure H Y⟩

/-- Classical CSP instances are always quantum CSP instances:
$\mathrm{CSP}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\mathbb{H}}(\mathbf{Y})$. -/
theorem CSP_subset_quantumCSP (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] : CSP Y ⊆ quantumCSP H Y := by
  classical
  rw [quantumCSP_eq_CSP_quantumStructure]
  exact CSP_mono (homomorphic_to_quantumStructure H Y)

/-- Functorial action $f^{\mathbb{H}} : \mathbf{Y}_1^{\mathbb{H}} \to \mathbf{Y}_2^{\mathbb{H}}$
of a homomorphism $f : \mathbf{Y}_1 \to \mathbf{Y}_2$ on quantum structures via `PVM.map f`. -/
@[expose] def quantumStructure_map (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} {Y₁ Y₂ : RelStructure σ}
    [Fintype Y₁.Carrier] [DecidableEq Y₁.Carrier]
    [Fintype Y₂.Carrier] [DecidableEq Y₂.Carrier] (f : Hom Y₁ Y₂) :
    Hom (quantumStructure H Y₁) (quantumStructure H Y₂) where
  toFun P := P.map f.toFun
  map_rel' R E_tuple hE := by
    rw [mem_quantumStructure_rel_iff_map] at hE ⊢
    rcases hE with ⟨F₁, hsupp₁, hmarg₁⟩
    refine ⟨F₁.map (fun z => f.toFun ∘ z), fun y₂ hy₂ => ?_, fun i => ?_⟩
    · rw [PVM.map_apply]
      refine Finset.sum_eq_zero fun z hz => hsupp₁ z fun hz_in => ?_
      have hfz : f.toFun ∘ z = y₂ := (Finset.mem_filter.mp hz).2
      exact hy₂ (hfz ▸ f.map_rel R hz_in)
    · change (E_tuple i).map f.toFun = (F₁.map (fun z => f.toFun ∘ z)).map (fun w => w i)
      rw [hmarg₁ i, PVM.map_map, PVM.map_map]; rfl

/-- Functoriality of $\mathbf{Y} \mapsto \mathbf{Y}^{\mathbb{H}}$: if
$\mathbf{Y}_1 \to \mathbf{Y}_2$, then $\mathbf{Y}_1^{\mathbb{H}} \to \mathbf{Y}_2^{\mathbb{H}}$. -/
theorem prop_YH_monadic (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} {Y₁ Y₂ : RelStructure σ}
    [Fintype Y₁.Carrier] [DecidableEq Y₁.Carrier]
    [Fintype Y₂.Carrier] [DecidableEq Y₂.Carrier]
    (h : Homomorphic Y₁ Y₂) :
    Homomorphic (quantumStructure H Y₁) (quantumStructure H Y₂) := by
  rcases h with ⟨f⟩; exact ⟨quantumStructure_map H f⟩

alias YH_monadic := prop_YH_monadic

/-! ## Section 4: Alice-to-Bob Strategies and Alice Power $\mathbf{Y}^{\to k}$
    (Sections 2.3 and 3.1) -/

/-- A classical strategy with Alice sending Bob one of $k$ prescribed messages (`Fin k`) consists
of Alice's constraint reply map $a_R : X^{\mathrm{ar}(R)} \to Y^{\mathrm{ar}(R)}$, Alice's message
map $m_R : X^{\mathrm{ar}(R)} \to [k]$, and Bob's variable reply map $b : X \times [k] \to Y$.
It is winning (perfect) if for every $R \in \sigma$ and $\mathbf{x} \in R^{\mathbf{X}}$,
$a_R(\mathbf{x}) \in R^{\mathbf{Y}}$ and $a_R(\mathbf{x})_i = b(x_i, m_R(\mathbf{x}))$ for all
$i \in [\mathrm{ar}(R)]$. -/
@[expose] def IsWinningAliceToBobStrategy {σ : RelSignature} (k : ℕ) (X Y : RelStructure σ)
    (a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier))
    (m : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k)
    (b : X.Carrier → Fin k → Y.Carrier) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
    a R x ∈ Y.rel R ∧ ∀ i : Fin (σ.arity R), a R x i = b (x i) (m R x)

lemma isWinningAliceToBobStrategy_def {σ : RelSignature} (k : ℕ) (X Y : RelStructure σ)
    (a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier))
    (m : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k)
    (b : X.Carrier → Fin k → Y.Carrier) :
    IsWinningAliceToBobStrategy k X Y a m b =
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        a R x ∈ Y.rel R ∧ ∀ i : Fin (σ.arity R), a R x i = b (x i) (m R x) := rfl

@[simp, grind =]
lemma isWinningAliceToBobStrategy_iff {σ : RelSignature} (k : ℕ) (X Y : RelStructure σ)
    (a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier))
    (m : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k)
    (b : X.Carrier → Fin k → Y.Carrier) :
    IsWinningAliceToBobStrategy k X Y a m b ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        a R x ∈ Y.rel R ∧ ∀ i : Fin (σ.arity R), a R x i = b (x i) (m R x) := Iff.rfl

/-- The set $\mathrm{CSP}^{\to k}(\mathbf{Y})$ of $\sigma$-structures $\mathbf{X}$ for which a
perfect classical strategy with Alice sending Bob one of $k$ prescribed messages exists. -/
@[expose] def GameAB (k : ℕ) {σ : RelSignature} (Y : RelStructure σ) : Set (RelStructure σ) :=
  {X | ∃ a m b, IsWinningAliceToBobStrategy k X Y a m b}

@[simp, grind =] lemma mem_GameAB_iff (k : ℕ) {σ : RelSignature} (X Y : RelStructure σ) :
    X ∈ GameAB k Y ↔ ∃ a m b, IsWinningAliceToBobStrategy k X Y a m b := Iff.rfl

/-- The $k$-fold Alice power $\mathbf{Y}^{\to k}$ of a $\sigma$-structure $\mathbf{Y}$ has carrier
$Y^k$ (`Fin k → Y.Carrier`), and a tuple $(\mathbf{x}^{(1)}, \dots, \mathbf{x}^{(r)})$ belongs to
$R^{\mathbf{Y}^{\to k}}$ if and only if there exists a coordinate $j \in [k]$ such that
$(x^{(1)}_j, \dots, x^{(r)}_j) \in R^{\mathbf{Y}}$. -/
@[expose] def alicePower (k : ℕ) {σ : RelSignature} (Y : RelStructure σ) : RelStructure σ where
  Carrier := Fin k → Y.Carrier
  rel R := { x : Fin (σ.arity R) → (Fin k → Y.Carrier) |
    ∃ j : Fin k, (fun i => x i j) ∈ Y.rel R }

alias defn_alice_power := alicePower

@[simp] lemma alicePower_carrier (k : ℕ) {σ : RelSignature} (Y : RelStructure σ) :
    (alicePower k Y).Carrier = (Fin k → Y.Carrier) := rfl

@[simp, grind =] lemma mem_alicePower_rel_iff (k : ℕ) {σ : RelSignature} (Y : RelStructure σ)
    (R : σ.Symbol) (x : Fin (σ.arity R) → (alicePower k Y).Carrier) :
    x ∈ (alicePower k Y).rel R ↔ ∃ j : Fin k, (fun i => x i j) ∈ Y.rel R := Iff.rfl

/-- Diagonal homomorphism $\mathbf{Y} \to \mathbf{Y}^{\to k}$ ($k \ge 1$) sending
$y \mapsto (y, \dots, y)$. -/
@[expose] def hom_to_alicePower (k : ℕ) [NeZero k] {σ : RelSignature} (Y : RelStructure σ) :
    Hom Y (alicePower k Y) where
  toFun y _ := y
  map_rel' _ _ hx := ⟨⟨0, NeZero.pos k⟩, hx⟩

/-- Coordinatewise functoriality of the Alice power: a homomorphism $f : \mathbf{X} \to \mathbf{Y}$
induces a homomorphism $\mathbf{X}^{\to k} \to \mathbf{Y}^{\to k}$. -/
@[expose] def alicePower_map (k : ℕ) {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) :
    Hom (alicePower k X) (alicePower k Y) where
  toFun x j := f (x j)
  map_rel' R x hx := by rcases hx with ⟨j, hj⟩; exact ⟨j, f.map_rel R hj⟩

/-- Equivalence between winning $k$-message Alice-to-Bob strategies for $\mathbf{X}, \mathbf{Y}$
and homomorphisms $\mathbf{X} \to \mathbf{Y}^{\to k}$ ($k \ge 1$). -/
theorem aliceToBobStrategy_iff_homomorphic_alicePower (k : ℕ) [NeZero k]
    {σ : RelSignature} (X Y : RelStructure σ) :
    (∃ a m b, IsWinningAliceToBobStrategy k X Y a m b) ↔
      Homomorphic X (alicePower k Y) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨a, m, b, hwin⟩; refine ⟨⟨b, fun R x hx => ?_⟩⟩
    obtain ⟨hrel, hcons⟩ := hwin R x hx; refine ⟨m R x, ?_⟩
    have heq : (fun i => b (x i) (m R x)) = a R x := funext fun i => (hcons i).symm
    change (fun i => b (x i) (m R x)) ∈ Y.rel R; rwa [heq]
  · rintro ⟨h⟩
    let j₀ : Fin k := ⟨0, NeZero.pos k⟩
    let m : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k := fun R x =>
      if hx : x ∈ X.rel R then Classical.choose (h.map_rel R hx) else j₀
    let a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → (Fin (σ.arity R) → Y.Carrier) :=
      fun R x i => h (x i) (m R x)
    refine ⟨a, m, h.toFun, fun R x hx => ⟨?_, fun _ => rfl⟩⟩
    dsimp [a, m]; split_ifs; exact Classical.choose_spec (h.map_rel R hx)

/-! ## Section 5: Bob-to-Alice Strategies and Bob Power $\mathbf{Y}^{\leftarrow k}$
    (Sections 2.4 and 3.2) -/

/-- A classical strategy with Bob sending Alice one of $k$ prescribed messages (`Fin k`) consists
of Bob's variable reply map $b : X \to Y$, Bob's message map $m : X \to [k]$, and Alice's
constraint reply map $a_R : X^{\mathrm{ar}(R)} \times [k] \to Y^{\mathrm{ar}(R)}$. It is winning
(perfect) if for every $R \in \sigma$ and $\mathbf{x} \in R^{\mathbf{X}}$,
$a_R(\mathbf{x}, s) \in R^{\mathbf{Y}}$ for every message $s \in [k]$ and
$a_R(\mathbf{x}, m(x_i))_i = b(x_i)$ for all $i \in [\mathrm{ar}(R)]$. -/
@[expose] def IsWinningBobToAliceStrategy {σ : RelSignature} (k : ℕ) (X Y : RelStructure σ)
    (b : X.Carrier → Y.Carrier) (m : X.Carrier → Fin k)
    (a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k →
      (Fin (σ.arity R) → Y.Carrier)) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
    (∀ s : Fin k, a R x s ∈ Y.rel R) ∧
    (∀ i : Fin (σ.arity R), a R x (m (x i)) i = b (x i))

lemma isWinningBobToAliceStrategy_def {σ : RelSignature} (k : ℕ) (X Y : RelStructure σ)
    (b : X.Carrier → Y.Carrier) (m : X.Carrier → Fin k)
    (a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k →
      (Fin (σ.arity R) → Y.Carrier)) :
    IsWinningBobToAliceStrategy k X Y b m a =
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ s : Fin k, a R x s ∈ Y.rel R) ∧
        (∀ i : Fin (σ.arity R), a R x (m (x i)) i = b (x i)) := rfl

@[simp, grind =]
lemma isWinningBobToAliceStrategy_iff {σ : RelSignature} (k : ℕ) (X Y : RelStructure σ)
    (b : X.Carrier → Y.Carrier) (m : X.Carrier → Fin k)
    (a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k →
      (Fin (σ.arity R) → Y.Carrier)) :
    IsWinningBobToAliceStrategy k X Y b m a ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ s : Fin k, a R x s ∈ Y.rel R) ∧
        (∀ i : Fin (σ.arity R), a R x (m (x i)) i = b (x i)) := Iff.rfl

/-- The set $\mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$ of $\sigma$-structures $\mathbf{X}$ for which
a perfect classical strategy with Bob sending Alice one of $k$ prescribed messages exists. -/
@[expose] def GameBA (k : ℕ) {σ : RelSignature} (Y : RelStructure σ) : Set (RelStructure σ) :=
  {X | ∃ b m a, IsWinningBobToAliceStrategy k X Y b m a}

@[simp, grind =] lemma mem_GameBA_iff (k : ℕ) {σ : RelSignature} (X Y : RelStructure σ) :
    X ∈ GameBA k Y ↔ ∃ b m a, IsWinningBobToAliceStrategy k X Y b m a := Iff.rfl

/-- The $k$-fold Bob power $\mathbf{Y}^{\leftarrow k}$ of a $\sigma$-structure $\mathbf{Y}$ has
carrier $[k] \times Y$ (`Fin k × Y.Carrier`), and a tuple $((i_1, y_1), \dots, (i_r, y_r))$ belongs
to $R^{\mathbf{Y}^{\leftarrow k}}$ if and only if for every $s \in [k]$ there exists a tuple
$\tilde{\mathbf{y}} \in R^{\mathbf{Y}}$ such that $i_j = s \implies y_j = \tilde{y}_j$ for all
$j \in [\mathrm{ar}(R)]$. -/
@[expose] def bobPower (k : ℕ) {σ : RelSignature} (Y : RelStructure σ) : RelStructure σ where
  Carrier := Fin k × Y.Carrier
  rel R := { x : Fin (σ.arity R) → (Fin k × Y.Carrier) |
    ∀ s : Fin k, ∃ y ∈ Y.rel R, ∀ j : Fin (σ.arity R), (x j).1 = s → (x j).2 = y j }

alias defn_bob_power := bobPower

@[simp] lemma bobPower_carrier (k : ℕ) {σ : RelSignature} (Y : RelStructure σ) :
    (bobPower k Y).Carrier = (Fin k × Y.Carrier) := rfl

@[simp, grind =] lemma mem_bobPower_rel_iff (k : ℕ) {σ : RelSignature} (Y : RelStructure σ)
    (R : σ.Symbol) (x : Fin (σ.arity R) → (bobPower k Y).Carrier) :
    x ∈ (bobPower k Y).rel R ↔
      ∀ s : Fin k, ∃ y ∈ Y.rel R, ∀ j : Fin (σ.arity R), (x j).1 = s → (x j).2 = y j := Iff.rfl

/-- Canonical embedding homomorphism $\mathbf{Y} \to \mathbf{Y}^{\leftarrow k}$ ($k \ge 1$) sending
$y \mapsto (0, y)$. -/
@[expose] def hom_to_bobPower (k : ℕ) [NeZero k] {σ : RelSignature} (Y : RelStructure σ) :
    Hom Y (bobPower k Y) where
  toFun y := (⟨0, NeZero.pos k⟩, y)
  map_rel' _ x hx _ := ⟨x, hx, fun _ _ => rfl⟩

/-- Functoriality of the Bob power: a homomorphism $f : \mathbf{X} \to \mathbf{Y}$ induces a
homomorphism $\mathbf{X}^{\leftarrow k} \to \mathbf{Y}^{\leftarrow k}$ via
$(s, x) \mapsto (s, f(x))$. -/
@[expose] def bobPower_map (k : ℕ) {σ : RelSignature} {X Y : RelStructure σ} (f : Hom X Y) :
    Hom (bobPower k X) (bobPower k Y) where
  toFun p := (p.1, f p.2)
  map_rel' R x hx s := by
    obtain ⟨y, hy, hcons⟩ := hx s
    exact ⟨f ∘ y, f.map_rel R hy, fun j hj => congr_arg f (hcons j hj)⟩

/-- Equivalence between winning $k$-message Bob-to-Alice strategies for $\mathbf{X}, \mathbf{Y}$
and homomorphisms $\mathbf{X} \to \mathbf{Y}^{\leftarrow k}$. -/
theorem bobToAliceStrategy_iff_homomorphic_bobPower (k : ℕ)
    {σ : RelSignature} (X Y : RelStructure σ) :
    (∃ b m a, IsWinningBobToAliceStrategy k X Y b m a) ↔
      Homomorphic X (bobPower k Y) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨b, m, a, hwin⟩; refine ⟨⟨fun x => (m x, b x), fun R x hx s => ?_⟩⟩
    obtain ⟨hrel, hcons⟩ := hwin R x hx
    refine ⟨a R x s, hrel s, fun j hj => ?_⟩; dsimp at hj ⊢; rw [← hj, hcons j]
  · rintro ⟨h⟩
    let b : X.Carrier → Y.Carrier := fun x => (h x).2
    let m : X.Carrier → Fin k := fun x => (h x).1
    let a : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → Fin k →
        (Fin (σ.arity R) → Y.Carrier) := fun R x s =>
      if hx : x ∈ X.rel R then Classical.choose (h.map_rel R hx s) else fun i => b (x i)
    refine ⟨b, m, a, fun R x hx => ⟨fun s => ?_, fun i => ?_⟩⟩
    · dsimp [a]; split_ifs; exact (Classical.choose_spec (h.map_rel R hx s)).1
    · dsimp [a]; split_ifs
      exact ((Classical.choose_spec (h.map_rel R hx (m (x i)))).2 i rfl).symm

/-! ## Section 6: Canonical Benchmark CSP Signatures and Structures -/

/-- Signature with a single $r$-ary relation symbol `Unit`. -/
@[expose] def nArySig (r : ℕ) : RelSignature where
  Symbol := Unit
  arity _ := r

@[simp] lemma nArySig_arity (r : ℕ) (u : (nArySig r).Symbol) : (nArySig r).arity u = r := rfl

/-- Signature with a single binary relation symbol `Unit` of arity $2$ (digraphs/graphs). -/
abbrev binarySig : RelSignature := nArySig 2
/-- Signature with a single ternary relation symbol `Unit` of arity $3$. -/
abbrev ternarySig : RelSignature := nArySig 3

/-- The complete graph (clique) $\mathbf{K}_n$ on $n$ vertices (`Fin n`), with binary inequality
relation $\{(x_0, x_1) \in [n]^2 \mid x_0 \neq x_1\}$. -/
@[expose] def completeGraph (n : ℕ) : RelStructure binarySig where
  Carrier := Fin n
  rel _ := {x : Fin 2 → Fin n | x 0 ≠ x 1}

@[simp] lemma completeGraph_carrier (n : ℕ) : (completeGraph n).Carrier = Fin n := rfl
@[simp, grind =] lemma mem_completeGraph_rel_iff (n : ℕ) (u : binarySig.Symbol)
    (x : Fin 2 → Fin n) : x ∈ (completeGraph n).rel u ↔ x 0 ≠ x 1 := Iff.rfl

/-- The single directed edge $\mathbf{D}_2$ on $2$ vertices (`Fin 2`), with relation
$\{(0, 1)\}$. -/
@[expose] def directedEdge : RelStructure binarySig where
  Carrier := Fin 2
  rel _ := {x : Fin 2 → Fin 2 | x 0 = 0 ∧ x 1 = 1}

@[simp] lemma directedEdge_carrier : directedEdge.Carrier = Fin 2 := rfl
@[simp, grind =] lemma mem_directedEdge_rel_iff (u : binarySig.Symbol) (x : Fin 2 → Fin 2) :
    x ∈ directedEdge.rel u ↔ x 0 = 0 ∧ x 1 = 1 := Iff.rfl

/-- The $r$-ary Not-All-Equal structure $\mathbf{NAE}_n$ on domain `Fin n`, containing all
non-constant $r$-tuples $\{y : [r] \to [n] \mid \neg \forall i, j,\, y_i = y_j\}$. -/
@[expose] def naeStructure (r n : ℕ) : RelStructure (nArySig r) where
  Carrier := Fin n
  rel _ := {y : Fin r → Fin n | ¬∀ i j : Fin r, y i = y j}

@[simp] lemma naeStructure_carrier (r n : ℕ) : (naeStructure r n).Carrier = Fin n := rfl
@[simp, grind =] lemma mem_naeStructure_rel_iff (r n : ℕ) (u : (nArySig r).Symbol)
    (y : Fin r → Fin n) : y ∈ (naeStructure r n).rel u ↔ ¬∀ i j : Fin r, y i = y j := Iff.rfl

/-- The $r$-ary Rainbow structure $\mathbf{RB}_n$ on domain `Fin n`, containing all $r$-tuples
with pairwise distinct entries (`Function.Injective y`). -/
@[expose] def rainbowStructure (r n : ℕ) : RelStructure (nArySig r) where
  Carrier := Fin n
  rel _ := {y : Fin r → Fin n | Function.Injective y}

@[simp] lemma rainbowStructure_carrier (r n : ℕ) : (rainbowStructure r n).Carrier = Fin n := rfl
@[simp, grind =] lemma mem_rainbowStructure_rel_iff (r n : ℕ) (u : (nArySig r).Symbol)
    (y : Fin r → Fin n) : y ∈ (rainbowStructure r n).rel u ↔ Function.Injective y := Iff.rfl

/-- The Boolean ternary structure $\mathbf{1\text{-in-}3}$ on domain `Fin 2`, with relation
$\{(1,0,0), (0,1,0), (0,0,1)\}$ (i.e., triples with a unique coordinate equal to $1$). -/
@[expose] def oneInThreeStructure : RelStructure ternarySig where
  Carrier := Fin 2
  rel _ := {y : Fin 3 → Fin 2 | ∃! i : Fin 3, y i = 1}

@[simp] lemma oneInThreeStructure_carrier : oneInThreeStructure.Carrier = Fin 2 := rfl
@[simp, grind =] lemma mem_oneInThreeStructure_rel_iff (u : ternarySig.Symbol)
    (y : Fin 3 → Fin 2) : y ∈ oneInThreeStructure.rel u ↔ ∃! i : Fin 3, y i = 1 := Iff.rfl

end Papers.arxiv_2503_23206
