module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. van Nispen, "Coherent Conditions:
   Algebraic Geometry for Arbitrary Classes of Algebras", arXiv:2510.23647,
   https://arxiv.org/abs/2510.23647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import Mathlib.ModelTheory.FinitelyGenerated
public import Mathlib.Order.Closure

/-!
# Class Operators, Coherent Conditions, and Radical Congruences

This module formalizes Sections 1.1, 2.1, and 2.2 of `arXiv:2510.23647v1` inside
`namespace Papers.arxiv_2510_23647` on top of `FirstOrder.Language` and
`PaperLib.ModelTheory.UniversalAlgebra`:

- Section 1.1: Class operators `classISP`, `classQ`, `classFinGen`, and separation classes
  (`Separates`, `IsSeparatedBy`, `IsNSeparatedBy`, `IsDiscriminatedBy`, `classRes`, `classSepOmega`,
  `classDis`), including `n = 0` in `n`-separation.
- Section 2.1: Coherent conditions (`CoherentCondition`), natural projection spectrum embeddings
  (Proposition 2.1), class-induced coherent conditions `specOfClass` and `phi` (Proposition 2.2),
  fundamental classes `fundamentalClass` (Proposition 2.3 and Lemma 2.4), and the coherency
  theorem `Φ_V(F(φ)) = φ` and `F(Φ_V(K)) = IS(K)` (Theorem 2.5).
- Section 2.2: `φ`-radical congruences `rspecCong`/`rspec`, `radCong`/`rad`, `nilCong`/`nil`,
  `redCong`/`red`, `IsReduced` (Proposition 2.6), quotient commutation (Lemma 2.7 and
  Corollary 2.8), the radical coherent condition `radical` (Theorem 2.9), prevariety
  characterization `F(√(Φ_V(K))) = ISP(K)` (Theorem 2.10), and characterization of radical
  coherent conditions (Corollary 2.11).

## Main declarations

- `Papers.arxiv_2510_23647.classISP`, `Papers.arxiv_2510_23647.classQ`,
  `Papers.arxiv_2510_23647.classFinGen`, `Papers.arxiv_2510_23647.IsSeparatedBy`,
  `Papers.arxiv_2510_23647.IsNSeparatedBy`, `Papers.arxiv_2510_23647.IsDiscriminatedBy`,
  `Papers.arxiv_2510_23647.classRes`, `Papers.arxiv_2510_23647.classSepOmega`,
  `Papers.arxiv_2510_23647.classDis`: class operators and separation predicates.
- `Papers.arxiv_2510_23647.CoherentCondition`, `Papers.arxiv_2510_23647.specOfClass`,
  `Papers.arxiv_2510_23647.phi`, `Papers.arxiv_2510_23647.fundamentalClass`,
  `Papers.arxiv_2510_23647.phi_fundamentalClass`,
  `Papers.arxiv_2510_23647.fundamentalClass_phi`: coherent conditions and coherency theorem.
- `Papers.arxiv_2510_23647.radCong`, `Papers.arxiv_2510_23647.radClosureOp`,
  `Papers.arxiv_2510_23647.radical`, `Papers.arxiv_2510_23647.fundamentalClass_radical_phi`,
  `Papers.arxiv_2510_23647.radicalCharacterization_tfae`: `φ`-radicals and `ISP(K)`.

## Source correspondence

- `UAGfromCoherentConditions.tex` (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29):
  Section 1.1, Section 2.1 (Propositions 2.1–2.3, Lemma 2.4, Theorem 2.5), and Section 2.2
  (Proposition 2.6, Lemma 2.7, Corollary 2.8, Theorems 2.9–2.10, Corollary 2.11).
-/

@[expose] public section

universe u v w w' w''

open FirstOrder CategoryTheory

namespace Papers.arxiv_2510_23647

/-! ### Section 1.1: Class Operators and Separation -/

section ClassOperators

variable {L : Language.{u, v}}

/-- Prevariety closure operator `ISP(K) = IS(P(K))` on classes of bundled `L`-structures. -/
def classISP (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  Language.classS (Language.classP K)

/-- Definitional equality for `classISP`. -/
theorem classISP_def (K : Set (Bundled.{w} L.Structure)) :
    classISP K = Language.classS (Language.classP K) := rfl

/-- Membership characterization for `classISP K`. -/
@[simp, grind =] theorem mem_classISP_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classISP K ↔ B ∈ Language.classS (Language.classP K) := Iff.rfl

/-- Every class `K` is contained in `ISP(K)`. -/
theorem subset_classISP (K : Set (Bundled.{w} L.Structure)) : K ⊆ classISP K :=
  fun _ hA ↦ Language.subset_classS _ (Language.subset_classP K hA)

/-- `classISP` is monotone. -/
theorem classISP_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classISP K₁ ⊆ classISP K₂ :=
  Language.classS_mono (Language.classP_mono h)

/-- The trivial algebra `PUnit` belongs to `ISP(K)` via the empty product. -/
theorem punit_mem_classISP (K : Set (Bundled.{w} L.Structure)) :
    Bundled.of (c := L.Structure) PUnit.{w + 1} ∈ classISP K :=
  Language.subset_classS _ (Language.punit_mem_classP K)

/-- `classISP` is invariant under `L`-isomorphism. -/
theorem mem_classISP_congr {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (e : A ≃[L] B) : A ∈ classISP K ↔ B ∈ classISP K :=
  Language.mem_classS_congr e

/-- `S(ISP(K)) = ISP(K)`. -/
@[simp] theorem classS_classISP (K : Set (Bundled.{w} L.Structure)) :
    Language.classS (classISP K) = classISP K :=
  Language.classS_idem (Language.classP K)

/-- `P(ISP(K)) = ISP(K)`. -/
@[simp] theorem classP_classISP (K : Set (Bundled.{w} L.Structure)) :
    Language.classP (classISP K) = classISP K := by
  refine Set.Subset.antisymm ?_ (Language.subset_classP (classISP K))
  refine (Language.classP_classS_subset (Language.classP K)).trans ?_
  rw [Language.classP_idem]
  exact Set.Subset.rfl

/-- `ISP(ISP(K)) = ISP(K)`. -/
@[simp] theorem classISP_idem (K : Set (Bundled.{w} L.Structure)) :
    classISP (classISP K) = classISP K := by
  rw [classISP_def, classP_classISP, classS_classISP]

/-- If `K ⊆ Mod(V.equations)`, then `ISP(K) ⊆ Mod(V.equations)`. -/
theorem classISP_subset_modelsFinEquations {V : L.Variety} {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    classISP K ⊆ Language.modelsFinEquations.{u, v, w} V.equations :=
  Language.classS_subset_modelsFinEquations (Language.classP_subset_modelsFinEquations hKV)

/-- Quasivariety closure `Q(K)`: bundled `L`-structures satisfying every finitary quasi-identity
that holds in all members of `K` (the least quasivariety containing `K`). -/
def classQ (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∀ q : L.QuasiIdentity, (∀ A ∈ K, q.Holds A) → q.Holds B}

/-- Definitional equality for `classQ`. -/
theorem classQ_def (K : Set (Bundled.{w} L.Structure)) :
    classQ K =
      {B : Bundled.{w} L.Structure | ∀ q : L.QuasiIdentity, (∀ A ∈ K, q.Holds A) → q.Holds B} :=
  rfl

/-- Membership characterization for `classQ K`. -/
@[simp, grind =] theorem mem_classQ_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classQ K ↔ ∀ q : L.QuasiIdentity, (∀ A ∈ K, q.Holds A) → q.Holds B := Iff.rfl

/-- `K ⊆ Q(K)`. -/
theorem subset_classQ (K : Set (Bundled.{w} L.Structure)) : K ⊆ classQ K :=
  fun _ hA _ hq ↦ hq _ hA

/-- `classQ` is monotone. -/
theorem classQ_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classQ K₁ ⊆ classQ K₂ :=
  fun _ hB q hq ↦ hB q fun A hA ↦ hq A (h hA)

/-- `Q(Q(K)) = Q(K)`. -/
@[simp] theorem classQ_idem (K : Set (Bundled.{w} L.Structure)) :
    classQ (classQ K) = classQ K :=
  Set.Subset.antisymm (fun _ hB q hq ↦ hB q fun _ hA ↦ hA q hq) (subset_classQ (classQ K))

/-- `Q(K)` satisfies the same finitary quasi-identities as `K`. -/
theorem quasiIdentity_holds_classQ_iff (K : Set (Bundled.{w} L.Structure))
    (q : L.QuasiIdentity) :
    (∀ B ∈ classQ K, q.Holds B) ↔ ∀ A ∈ K, q.Holds A :=
  ⟨fun h A hA ↦ h A (subset_classQ K hA), fun h _ hB ↦ hB q h⟩

/-- `ISP(K) ⊆ Q(K)`. -/
theorem classISP_subset_classQ (K : Set (Bundled.{w} L.Structure)) :
    classISP K ⊆ classQ K := by
  rintro B ⟨C, ⟨ι, A, hAK, ⟨eC⟩⟩, ⟨eB⟩⟩ q hq
  have hpi : q.Holds (∀ i, A i) := Language.QuasiIdentity.Holds.pi fun i ↦ hq _ (hAK i)
  exact (hpi.of_equiv eC.symm).of_embedding eB

/-- `Q(K)` is closed under `ISP`. -/
@[simp] theorem classISP_classQ (K : Set (Bundled.{w} L.Structure)) :
    classISP (classQ K) = classQ K :=
  Set.Subset.antisymm ((classISP_subset_classQ (classQ K)).trans_eq (classQ_idem K))
    (subset_classISP (classQ K))

/-- If `K ⊆ Mod(V.equations)`, then `Q(K) ⊆ Mod(V.equations)`. -/
theorem classQ_subset_modelsFinEquations {V : L.Variety} {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    classQ K ⊆ Language.modelsFinEquations.{u, v, w} V.equations := by
  intro B hBQ e he
  refine (Language.QuasiIdentity.ofEquation_holds_iff e.2.1 e.2.2).mp ?_
  refine hBQ (Language.QuasiIdentity.ofEquation e.1 e.2.1 e.2.2) fun A hAK ↦ ?_
  exact (Language.QuasiIdentity.ofEquation_holds_iff e.2.1 e.2.2).mpr (hKV hAK e he)

/-- Operator `K_ω`: the subclass of finitely generated algebras in `K`. -/
def classFinGen (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {A ∈ K | Language.Structure.FG L A}

/-- Definitional equality for `classFinGen`. -/
theorem classFinGen_def (K : Set (Bundled.{w} L.Structure)) :
    classFinGen K = {A : Bundled.{w} L.Structure | A ∈ K ∧ Language.Structure.FG L A} := rfl

/-- Membership characterization for `classFinGen K`. -/
@[simp, grind =] theorem mem_classFinGen_iff {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w} L.Structure} :
    A ∈ classFinGen K ↔ A ∈ K ∧ Language.Structure.FG L A := Iff.rfl

/-- `K_ω ⊆ K`. -/
theorem classFinGen_subset (K : Set (Bundled.{w} L.Structure)) : classFinGen K ⊆ K :=
  fun _ hA ↦ hA.1

/-- `classFinGen` is monotone. -/
theorem classFinGen_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classFinGen K₁ ⊆ classFinGen K₂ :=
  fun _ ⟨hA, hfg⟩ ↦ ⟨h hA, hfg⟩

/-- `(K_ω)_ω = K_ω`. -/
@[simp] theorem classFinGen_idem (K : Set (Bundled.{w} L.Structure)) :
    classFinGen (classFinGen K) = classFinGen K := by
  ext A
  simp

/-- A homomorphism `h : A →[L] B` separates elements `a` and `b` if `h a ≠ h b`. -/
def Separates {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (a b : A) : Prop :=
  h a ≠ h b

/-- Definitional equality for `Separates`. -/
theorem separates_def {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (a b : A) : Separates h a b = (h a ≠ h b) := rfl

/-- `Separates h a b` holds iff `h a ≠ h b`. -/
@[simp, grind =] theorem separates_iff {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (a b : A) : Separates h a b ↔ h a ≠ h b := Iff.rfl

/-- `Separates h a b` holds iff `(a, b) ∉ ker h`. -/
theorem separates_iff_not_ker {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (a b : A) : Separates h a b ↔ ¬ Language.Congruence.ker h a b := Iff.rfl

/-- `A` is separated by `K` if every pair `a₀ ≠ a₁` is separated by some homomorphism into `K`. -/
def IsSeparatedBy (K : Set (Bundled.{w'} L.Structure)) (A : Type w) [L.Structure A] : Prop :=
  ∀ a₀ a₁ : A, a₀ ≠ a₁ → ∃ B ∈ K, ∃ h : A →[L] B, h a₀ ≠ h a₁

/-- Definitional equality for `IsSeparatedBy`. -/
theorem isSeparatedBy_def (K : Set (Bundled.{w'} L.Structure)) (A : Type w) [L.Structure A] :
    IsSeparatedBy K A = ∀ a₀ a₁ : A, a₀ ≠ a₁ → ∃ B ∈ K, ∃ h : A →[L] B, h a₀ ≠ h a₁ := rfl

/-- Unfolding lemma for `IsSeparatedBy`. -/
@[simp, grind =] theorem isSeparatedBy_iff (K : Set (Bundled.{w'} L.Structure))
    (A : Type w) [L.Structure A] :
    IsSeparatedBy K A ↔ ∀ a₀ a₁ : A, a₀ ≠ a₁ → ∃ B ∈ K, ∃ h : A →[L] B, h a₀ ≠ h a₁ := Iff.rfl

/-- `A` is `n`-separated by `K` (`n ∈ ℕ`, including `n = 0`) if any `n` distinct pairs `a i ≠ b i`
are simultaneously separated by a single homomorphism `A →[L] B` with `B ∈ K`. -/
def IsNSeparatedBy (K : Set (Bundled.{w'} L.Structure)) (A : Type w) [L.Structure A]
    (n : ℕ) : Prop :=
  ∀ a b : Fin n → A, (∀ i, a i ≠ b i) → ∃ B ∈ K, ∃ h : A →[L] B, ∀ i, h (a i) ≠ h (b i)

/-- Definitional equality for `IsNSeparatedBy`. -/
theorem isNSeparatedBy_def (K : Set (Bundled.{w'} L.Structure)) (A : Type w) [L.Structure A]
    (n : ℕ) :
    IsNSeparatedBy K A n =
      ∀ a b : Fin n → A, (∀ i, a i ≠ b i) → ∃ B ∈ K, ∃ h : A →[L] B, ∀ i, h (a i) ≠ h (b i) :=
  rfl

/-- Unfolding lemma for `IsNSeparatedBy`. -/
@[simp, grind =] theorem isNSeparatedBy_iff (K : Set (Bundled.{w'} L.Structure))
    (A : Type w) [L.Structure A] (n : ℕ) :
    IsNSeparatedBy K A n ↔
      ∀ a b : Fin n → A, (∀ i, a i ≠ b i) → ∃ B ∈ K, ∃ h : A →[L] B, ∀ i, h (a i) ≠ h (b i) :=
  Iff.rfl

/-- `0`-separation means there exists a homomorphism from `A` into some member of `K`. -/
theorem isNSeparatedBy_zero_iff (K : Set (Bundled.{w'} L.Structure))
    (A : Type w) [L.Structure A] :
    IsNSeparatedBy K A 0 ↔ ∃ B ∈ K, Nonempty (A →[L] B) := by
  constructor
  · intro h
    obtain ⟨B, hB, φ, _⟩ := h Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i)
    exact ⟨B, hB, ⟨φ⟩⟩
  · rintro ⟨B, hB, ⟨φ⟩⟩ _ _ _
    exact ⟨B, hB, φ, fun i ↦ Fin.elim0 i⟩

/-- `1`-separation agrees with `IsSeparatedBy`. -/
theorem isSeparatedBy_iff_isNSeparatedBy_one (K : Set (Bundled.{w'} L.Structure))
    (A : Type w) [L.Structure A] :
    IsSeparatedBy K A ↔ IsNSeparatedBy K A 1 := by
  constructor
  · intro h a b hab
    obtain ⟨B, hB, φ, hφ⟩ := h (a 0) (b 0) (hab 0)
    refine ⟨B, hB, φ, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hφ
  · intro h a₀ a₁ hne
    obtain ⟨B, hB, φ, hφ⟩ := h (fun _ ↦ a₀) (fun _ ↦ a₁) fun _ ↦ hne
    exact ⟨B, hB, φ, hφ 0⟩

/-- `n`-separation implies `m`-separation for all `m ≤ n` whenever `Nontrivial A` or `0 < m` or
`n = 0`. -/
theorem IsNSeparatedBy.of_le {K : Set (Bundled.{w'} L.Structure)} {A : Type w} [L.Structure A]
    {m n : ℕ} (hmn : m ≤ n) (hA : IsNSeparatedBy K A n)
    (hne : Nontrivial A ∨ 0 < m ∨ n = 0) :
    IsNSeparatedBy K A m := by
  rcases hne with ⟨x₀, y₀, hxy⟩ | hmpos | rfl
  · by_cases hm0 : m = 0
    · subst hm0
      exact (isNSeparatedBy_zero_iff K A).mpr
        (let ⟨B, hB, φ, _⟩ := hA (fun _ ↦ x₀) (fun _ ↦ y₀) fun _ ↦ hxy; ⟨B, hB, ⟨φ⟩⟩)
    · intro a b hab
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      let g : Fin n → Fin m := fun i ↦ if hi : i.1 < m then ⟨i.1, hi⟩ else ⟨0, hmpos⟩
      obtain ⟨B, hB, φ, hφ⟩ := hA (a ∘ g) (b ∘ g) fun i ↦ hab (g i)
      refine ⟨B, hB, φ, fun j ↦ ?_⟩
      have hgj : g ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩ = j := by
        simp [g, j.2]
      simpa [hgj] using hφ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩
  · intro a b hab
    let g : Fin n → Fin m := fun i ↦ if hi : i.1 < m then ⟨i.1, hi⟩ else ⟨0, hmpos⟩
    obtain ⟨B, hB, φ, hφ⟩ := hA (a ∘ g) (b ∘ g) fun i ↦ hab (g i)
    refine ⟨B, hB, φ, fun j ↦ ?_⟩
    have hgj : g ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩ = j := by
      simp [g, j.2]
    simpa [hgj] using hφ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩
  · obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact hA

/-- `A` is discriminated by `K` if every finite subset `W ⊆ A` injects under some homomorphism into
a member of `K`. -/
def IsDiscriminatedBy (K : Set (Bundled.{w'} L.Structure)) (A : Type w) [L.Structure A] : Prop :=
  ∀ W : Finset A, ∃ B ∈ K, ∃ h : A →[L] B, Set.InjOn h W

/-- Definitional equality for `IsDiscriminatedBy`. -/
theorem isDiscriminatedBy_def (K : Set (Bundled.{w'} L.Structure)) (A : Type w) [L.Structure A] :
    IsDiscriminatedBy K A = ∀ W : Finset A, ∃ B ∈ K, ∃ h : A →[L] B, Set.InjOn h W := rfl

/-- Unfolding lemma for `IsDiscriminatedBy`. -/
@[simp, grind =] theorem isDiscriminatedBy_iff (K : Set (Bundled.{w'} L.Structure))
    (A : Type w) [L.Structure A] :
    IsDiscriminatedBy K A ↔ ∀ W : Finset A, ∃ B ∈ K, ∃ h : A →[L] B, Set.InjOn h W := Iff.rfl

/-- `Res(K)`: class of structures separated by `K`. -/
def classRes (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {A | IsSeparatedBy K A}

/-- `Sep_ω(K)`: class of structures `n`-separated by `K` for all `n : ℕ`. -/
def classSepOmega (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {A | ∀ n : ℕ, IsNSeparatedBy K A n}

/-- `Dis(K)`: class of structures discriminated by `K`. -/
def classDis (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {A | IsDiscriminatedBy K A}

/-- `IsSeparatedBy` is preserved under `L`-embeddings. -/
theorem IsSeparatedBy.of_embedding {K : Set (Bundled.{w'} L.Structure)}
    {A : Type w} {B : Type w''} [L.Structure A] [L.Structure B]
    (e : B ↪[L] A) (hA : IsSeparatedBy K A) : IsSeparatedBy K B := by
  intro b₀ b₁ hb
  obtain ⟨C, hC, h, hh⟩ := hA (e b₀) (e b₁) (e.injective.ne hb)
  exact ⟨C, hC, h.comp e.toHom, hh⟩

/-- `IsNSeparatedBy` is preserved under `L`-embeddings. -/
theorem IsNSeparatedBy.of_embedding {K : Set (Bundled.{w'} L.Structure)}
    {A : Type w} {B : Type w''} [L.Structure A] [L.Structure B]
    (e : B ↪[L] A) {n : ℕ} (hA : IsNSeparatedBy K A n) : IsNSeparatedBy K B n := by
  intro a b hab
  obtain ⟨C, hC, h, hh⟩ := hA (e ∘ a) (e ∘ b) fun i ↦ e.injective.ne (hab i)
  exact ⟨C, hC, h.comp e.toHom, hh⟩

/-- `IsDiscriminatedBy` is preserved under `L`-embeddings. -/
theorem IsDiscriminatedBy.of_embedding {K : Set (Bundled.{w'} L.Structure)}
    {A : Type w} {B : Type w''} [L.Structure A] [L.Structure B]
    (e : B ↪[L] A) (hA : IsDiscriminatedBy K A) : IsDiscriminatedBy K B := by
  classical
  intro W
  obtain ⟨C, hC, h, hh⟩ := hA (W.image e)
  refine ⟨C, hC, h.comp e.toHom, fun b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  exact e.injective (hh (Finset.mem_image_of_mem e hb₁) (Finset.mem_image_of_mem e hb₂) heq)

/-- `classRes K` is closed under `L`-embeddings (`IS`). -/
@[simp] theorem classS_classRes (K : Set (Bundled.{w} L.Structure)) :
    Language.classS (classRes K) = classRes K := by
  refine Set.Subset.antisymm ?_ (Language.subset_classS _)
  rintro B ⟨A, hA, ⟨e⟩⟩
  exact hA.of_embedding e

/-- `classSepOmega K` is closed under `L`-embeddings (`IS`). -/
@[simp] theorem classS_classSepOmega (K : Set (Bundled.{w} L.Structure)) :
    Language.classS (classSepOmega K) = classSepOmega K := by
  refine Set.Subset.antisymm ?_ (Language.subset_classS _)
  rintro B ⟨A, hA, ⟨e⟩⟩ n
  exact (hA n).of_embedding e

/-- `classDis K` is closed under `L`-embeddings (`IS`). -/
@[simp] theorem classS_classDis (K : Set (Bundled.{w} L.Structure)) :
    Language.classS (classDis K) = classDis K := by
  refine Set.Subset.antisymm ?_ (Language.subset_classS _)
  rintro B ⟨A, hA, ⟨e⟩⟩
  exact hA.of_embedding e

/-- Every structure separated by `K` belongs to `ISP(K)` (over an algebraic language). -/
theorem classRes_subset_classISP [L.IsAlgebraic] (K : Set (Bundled.{w} L.Structure)) :
    classRes K ⊆ classISP K := by
  intro A hA
  let I := {p : A × A // p.1 ≠ p.2}
  choose B hBK φ hφ using fun p : I ↦ hA p.1.1 p.1.2 p.2
  have hinj : Function.Injective (Language.Hom.pi φ) := by
    intro a₁ a₂ heq
    by_contra hne
    exact hφ ⟨(a₁, a₂), hne⟩ (congr_fun heq ⟨(a₁, a₂), hne⟩)
  refine ⟨Bundled.of (∀ p : I, B p), ?_, ⟨Language.Embedding.ofInjective hinj⟩⟩
  exact Language.pi_mem_classP hBK

/-- `Sep_ω(K) ⊆ Res(K)`. -/
theorem classSepOmega_subset_classRes (K : Set (Bundled.{w} L.Structure)) :
    classSepOmega K ⊆ classRes K :=
  fun A hA ↦ (isSeparatedBy_iff_isNSeparatedBy_one K A).mpr (hA 1)

/-- `Sep_ω(K) ⊆ ISP(K)` (over an algebraic language). -/
theorem classSepOmega_subset_classISP [L.IsAlgebraic] (K : Set (Bundled.{w} L.Structure)) :
    classSepOmega K ⊆ classISP K :=
  (classSepOmega_subset_classRes K).trans (classRes_subset_classISP K)

end ClassOperators

/-! ### Section 2.1: Coherent Conditions, `Φ_V(K)`, and Fundamental Classes -/

section CoherentConditions

variable {L : Language.{u, v}}

/-- A coherent condition `φ` on a variety `V` assigns to each `V`-algebra `A` its `φ`-spectrum
`φ.spec A hA ⊆ L.Congruence A`, closed under homomorphism preimages and congruence quotients. -/
structure CoherentCondition (V : L.Variety) : Type (max u v (w + 1)) where
  /-- Assignment of `φ`-distinguished congruences to every `V`-model `A`. -/
  spec : ∀ (A : Type w) [L.Structure A], V.Models A → Set (L.Congruence A)
  /-- Preimages of `φ`-distinguished congruences along homomorphisms are `φ`-distinguished. -/
  comap_mem : ∀ {A B : Type w} [L.Structure A] [L.Structure B]
    (hA : V.Models A) (hB : V.Models B) (h : A →[L] B) {θ : L.Congruence B},
    θ ∈ spec B hB → θ.comap h ∈ spec A hA
  /-- Passing to a quotient `A/θ` maps `ψ ≥ θ` in `Spec^φ A` to `ψ/θ ∈ Spec^φ (A/θ)`. -/
  quotCongruence_mem : ∀ {A : Type w} [L.Structure A] (hA : V.Models A)
    {θ ψ : L.Congruence A} (hle : θ ≤ ψ),
    ψ ∈ spec A hA → Language.Congruence.quotCongruence hle ∈ spec θ.Quotient (hA.quotient θ)

/-- Extensionality for `CoherentCondition V`. -/
@[ext] theorem CoherentCondition.ext {V : L.Variety}
    {φ₁ φ₂ : CoherentCondition.{u, v, w} V}
    (h : ∀ (A : Type w) [L.Structure A] (hA : V.Models A), φ₁.spec A hA = φ₂.spec A hA) :
    φ₁ = φ₂ := by
  rcases φ₁ with ⟨s₁, c₁, q₁⟩
  rcases φ₂ with ⟨s₂, c₂, q₂⟩
  have hs : s₁ = s₂ := funext fun A ↦ funext fun _ ↦ funext fun hA ↦ h A hA
  subst hs
  rfl

/-- Quotient congruence `ψ/θ` is `φ`-distinguished in `A/θ` iff `ψ` is `φ`-distinguished in `A`. -/
theorem CoherentCondition.quotCongruence_mem_iff {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    {θ ψ : L.Congruence A} (hle : θ ≤ ψ) :
    Language.Congruence.quotCongruence hle ∈ φ.spec θ.Quotient (hA.quotient θ) ↔
      ψ ∈ φ.spec A hA := by
  refine ⟨fun hq ↦ ?_, φ.quotCongruence_mem hA hle⟩
  have hcom := φ.comap_mem hA (hA.quotient θ) θ.quotMk hq
  have heq : (Language.Congruence.quotCongruence hle).comap θ.quotMk = ψ := by
    ext x y
    exact Language.Congruence.quotCongruence_quotMk hle x y
  rwa [heq] at hcom

/-- Proposition 2.1: `π_θ⁻¹ = comap θ.quotMk` embeds `Spec^φ (A/θ)` injectively into `Spec^φ A`. -/
theorem CoherentCondition.comap_quotMk_injOn_spec {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    (θ : L.Congruence A) :
    Set.InjOn (Language.Congruence.comap θ.quotMk) (φ.spec θ.Quotient (hA.quotient θ)) := by
  intro η₁ _ η₂ _ heq
  exact (Language.Congruence.correspondence θ).symm.injective (Subtype.ext heq)

/-- Proposition 2.1: Image of `Spec^φ (A/θ)` under `comap θ.quotMk` equals
`{ψ ∈ Spec^φ A | θ ≤ ψ}`. -/
theorem CoherentCondition.image_comap_quotMk_spec {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    (θ : L.Congruence A) :
    Language.Congruence.comap θ.quotMk '' (φ.spec θ.Quotient (hA.quotient θ)) =
      {ψ ∈ φ.spec A hA | θ ≤ ψ} := by
  ext ψ
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine ⟨φ.comap_mem hA (hA.quotient θ) θ.quotMk hη, fun x y hxy ↦ ?_⟩
    change η (θ.quotMk x) (θ.quotMk y)
    rw [Language.Congruence.quotMk_eq_iff.mpr hxy]
    exact η.refl _
  · rintro ⟨hψ, hθψ⟩
    refine ⟨Language.Congruence.quotCongruence hθψ, φ.quotCongruence_mem hA hθψ hψ, ?_⟩
    ext x y
    exact Language.Congruence.quotCongruence_quotMk hθψ x y

/-- The `K`-spectrum `specOfClass K B`: congruences `θ` on `B` whose quotient `B/θ` embeds into
some algebra of `K` (equivalently, `B/θ ∈ IS(K)` when universes agree). Defined across arbitrary
universes `w'` (of `K`) and `w` (of `B`). -/
def specOfClass (K : Set (Bundled.{w'} L.Structure)) (B : Type w) [L.Structure B] :
    Set (L.Congruence B) :=
  {θ | ∃ A ∈ K, Nonempty (θ.Quotient ↪[L] A)}

/-- Definitional equality for `specOfClass`. -/
theorem specOfClass_def (K : Set (Bundled.{w'} L.Structure)) (B : Type w) [L.Structure B] :
    specOfClass K B = {θ : L.Congruence B | ∃ A ∈ K, Nonempty (θ.Quotient ↪[L] A)} := rfl

/-- Membership characterization for `specOfClass`. -/
@[simp, grind =] theorem mem_specOfClass_iff {K : Set (Bundled.{w'} L.Structure)}
    {B : Type w} [L.Structure B] {θ : L.Congruence B} :
    θ ∈ specOfClass K B ↔ ∃ A ∈ K, Nonempty (θ.Quotient ↪[L] A) := Iff.rfl

/-- `specOfClass K` agrees with `B/θ ∈ IS(K)` when `B` and `K` share the same universe. -/
theorem mem_specOfClass_iff_mem_classS {K : Set (Bundled.{w} L.Structure)}
    {B : Type w} [L.Structure B] {θ : L.Congruence B} :
    θ ∈ specOfClass K B ↔ Bundled.of (c := L.Structure) θ.Quotient ∈ Language.classS K :=
  Iff.rfl

/-- `specOfClass K` is closed under homomorphism pullbacks (Proposition 2.2, first property). -/
theorem comap_mem_specOfClass [L.IsAlgebraic] {K : Set (Bundled.{w'} L.Structure)}
    {A : Type w} {B : Type w''} [L.Structure A] [L.Structure B] (h : A →[L] B)
    {θ : L.Congruence B} (hθ : θ ∈ specOfClass K B) :
    θ.comap h ∈ specOfClass K A := by
  obtain ⟨C, hCK, ⟨e⟩⟩ := hθ
  let φ : A →[L] C := e.toHom.comp (θ.quotMk.comp h)
  have hker : Language.Congruence.ker φ = θ.comap h := by
    ext x y
    simp only [Language.Congruence.ker_rel, φ, Language.Hom.comp_apply,
      Language.Congruence.comap_rel, Language.Embedding.coe_toHom]
    rw [e.injective.eq_iff, Language.Congruence.quotMk_eq_iff]
  let g : (θ.comap h).Quotient →[L] C := (θ.comap h).lift φ hker.ge
  have hginj : Function.Injective g :=
    (Language.Congruence.injective_lift_iff (c := θ.comap h) hker.ge).mpr hker.symm
  exact ⟨C, hCK, ⟨Language.Embedding.ofInjective hginj⟩⟩

/-- `specOfClass K` is closed under congruence quotients (Proposition 2.2, second property). -/
theorem quotCongruence_mem_specOfClass {K : Set (Bundled.{w'} L.Structure)}
    {A : Type w} [L.Structure A] {θ ψ : L.Congruence A} (hle : θ ≤ ψ)
    (hψ : ψ ∈ specOfClass K A) :
    Language.Congruence.quotCongruence hle ∈ specOfClass K θ.Quotient := by
  obtain ⟨C, hCK, ⟨e⟩⟩ := hψ
  exact ⟨C, hCK, ⟨e.comp (Language.Congruence.quotientQuotientEquiv hle).toEmbedding⟩⟩

/-- Coherence equivalence for `specOfClass`: `θ ∈ specOfClass K B` iff there is a homomorphism into
`K` with kernel `θ` (provided `L.IsAlgebraic`). -/
theorem mem_specOfClass_iff_exists_ker [L.IsAlgebraic] {K : Set (Bundled.{w'} L.Structure)}
    {B : Type w} [L.Structure B] {θ : L.Congruence B} :
    θ ∈ specOfClass K B ↔ ∃ A ∈ K, ∃ φ : B →[L] A, Language.Congruence.ker φ = θ := by
  constructor
  · rintro ⟨A, hAK, ⟨e⟩⟩
    refine ⟨A, hAK, e.toHom.comp θ.quotMk, ?_⟩
    ext x y
    simp [e.injective.eq_iff]
  · rintro ⟨A, hAK, φ, rfl⟩
    exact ⟨A, hAK, ⟨Language.Congruence.kerLiftEmbedding φ⟩⟩

/-- Monotonicity of `specOfClass` in `K`. -/
theorem specOfClass_mono {K₁ K₂ : Set (Bundled.{w'} L.Structure)} (h : K₁ ⊆ K₂)
    (B : Type w) [L.Structure B] :
    specOfClass K₁ B ⊆ specOfClass K₂ B :=
  fun _ ⟨A, hA, he⟩ ↦ ⟨A, h hA, he⟩

/-- Invariance of `specOfClass K` under `L`-isomorphisms across arbitrary universes. -/
theorem comap_mem_specOfClass_equiv_iff [L.IsAlgebraic] {K : Set (Bundled.{w'} L.Structure)}
    {A : Type w} {B : Type w''} [L.Structure A] [L.Structure B] (e : A ≃[L] B)
    (θ : L.Congruence B) :
    θ.comap e.toHom ∈ specOfClass K A ↔ θ ∈ specOfClass K B := by
  refine ⟨fun h ↦ ?_, comap_mem_specOfClass e.toHom⟩
  have h' := comap_mem_specOfClass e.symm.toHom h
  have heq : (θ.comap e.toHom).comap e.symm.toHom = θ := by
    ext x y
    simp
  rwa [heq] at h'

/-- Proposition 2.2: The coherent condition `Φ_V(K)` generated by a class `K` of `L`-structures. -/
def phi [L.IsAlgebraic] (V : L.Variety) (K : Set (Bundled.{w'} L.Structure)) :
    CoherentCondition.{u, v, w} V where
  spec B _ _ := specOfClass K B
  comap_mem := by
    intro _ _ _ _ _ _ h _ hθ
    exact comap_mem_specOfClass h hθ
  quotCongruence_mem := by
    intro _ _ _ _ _ hle hψ
    exact quotCongruence_mem_specOfClass hle hψ

/-- Evaluation of `(phi V K).spec`. -/
@[simp] theorem phi_spec [L.IsAlgebraic] (V : L.Variety) (K : Set (Bundled.{w'} L.Structure))
    (B : Type w) [L.Structure B] (hB : V.Models B) :
    (phi V K).spec B hB = specOfClass K B := rfl

/-- The fundamental class `F(φ)` of a coherent condition `φ` on `V`: algebras `A ∈ V` whose
diagonal congruence `⊥` is `φ`-distinguished. -/
def fundamentalClass {V : L.Variety} (φ : CoherentCondition.{u, v, w} V) :
    Set (Bundled.{w} L.Structure) :=
  {A : Bundled.{w} L.Structure | ∃ hA : V.Models A, (⊥ : L.Congruence A) ∈ φ.spec A hA}

/-- Definitional equality for `fundamentalClass`. -/
theorem fundamentalClass_def {V : L.Variety} (φ : CoherentCondition.{u, v, w} V) :
    fundamentalClass φ =
      {A : Bundled.{w} L.Structure | ∃ hA : V.Models A, (⊥ : L.Congruence A) ∈ φ.spec A hA} :=
  rfl

/-- Membership characterization for `fundamentalClass φ`. -/
@[simp, grind =] theorem mem_fundamentalClass_iff {V : L.Variety}
    {φ : CoherentCondition.{u, v, w} V} {A : Bundled.{w} L.Structure} :
    A ∈ fundamentalClass φ ↔ ∃ hA : V.Models A, (⊥ : L.Congruence A) ∈ φ.spec A hA := Iff.rfl

/-- Every algebra in `fundamentalClass φ` models `V`. -/
theorem fundamentalClass_subset_models {V : L.Variety} (φ : CoherentCondition.{u, v, w} V) :
    fundamentalClass φ ⊆ Language.modelsFinEquations.{u, v, w} V.equations :=
  fun A ⟨hA, _⟩ ↦ (V.models_iff_mem_modelsFinEquations A).mp hA

/-- Proposition 2.3: The fundamental class `F(φ)` is closed under embeddings (`IS`), hence under
isomorphisms and subalgebras. -/
theorem fundamentalClass_of_embedding {V : L.Variety} {φ : CoherentCondition.{u, v, w} V}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ fundamentalClass φ) (e : B ↪[L] A) :
    B ∈ fundamentalClass φ := by
  obtain ⟨hAV, hbot⟩ := hA
  have hBV : V.Models B := hAV.of_injective e.toHom e.injective
  refine ⟨hBV, ?_⟩
  have hcom := φ.comap_mem hBV hAV e.toHom hbot
  have hker : (⊥ : L.Congruence A).comap e.toHom = ⊥ := by
    ext x y
    exact e.injective.eq_iff
  rwa [hker] at hcom

/-- Proposition 2.3: `IS(F(φ)) = F(φ)`. -/
@[simp] theorem classS_fundamentalClass {V : L.Variety} (φ : CoherentCondition.{u, v, w} V) :
    Language.classS (fundamentalClass φ) = fundamentalClass φ :=
  Set.Subset.antisymm (fun _ ⟨_, hA, ⟨e⟩⟩ ↦ fundamentalClass_of_embedding hA e)
    (Language.subset_classS _)

private noncomputable def botQuotientEquiv [L.IsAlgebraic] (A : Type w) [L.Structure A] :
    (⊥ : L.Congruence A).Quotient ≃[L] A :=
  let hker : (⊥ : L.Congruence A) = Language.Congruence.ker (Language.Hom.id L A) := by
    ext x y; rfl
  Language.Equiv.ofBijective
    ((⊥ : L.Congruence A).lift (Language.Hom.id L A) hker.le)
    ⟨(Language.Congruence.injective_lift_iff (c := (⊥ : L.Congruence A))
      (φ := Language.Hom.id L A) hker.le).mpr hker,
      (Language.Congruence.surjective_lift_iff (c := (⊥ : L.Congruence A))
        (φ := Language.Hom.id L A) hker.le).mpr Function.surjective_id⟩

/-- Lemma 2.4: `F(φ)` coincides with the class of algebras isomorphic to `A/θ` for some `A ∈ V`
and `θ ∈ Spec^φ A`. -/
theorem mem_fundamentalClass_iff_exists_quotient [L.IsAlgebraic] {V : L.Variety}
    {φ : CoherentCondition.{u, v, w} V} {B : Bundled.{w} L.Structure} :
    B ∈ fundamentalClass φ ↔
      ∃ (A : Bundled.{w} L.Structure) (hA : V.Models A) (θ : L.Congruence A),
        θ ∈ φ.spec A hA ∧ Nonempty (B ≃[L] θ.Quotient) := by
  constructor
  · rintro ⟨hB, hbot⟩
    exact ⟨B, hB, ⊥, hbot, ⟨(botQuotientEquiv B).symm⟩⟩
  · rintro ⟨A, hA, θ, hθ, ⟨e⟩⟩
    have hq : Language.Congruence.quotCongruence (le_refl θ) ∈
        φ.spec θ.Quotient (hA.quotient θ) :=
      φ.quotCongruence_mem hA (le_refl θ) hθ
    rw [Language.Congruence.quotCongruence_refl] at hq
    exact fundamentalClass_of_embedding (A := Bundled.of θ.Quotient)
      ⟨hA.quotient θ, hq⟩ e.toEmbedding

/-- Theorem 2.5(1): For every coherent condition `φ` on `V`, `Φ_V(F(φ)) = φ`. -/
theorem phi_fundamentalClass [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) :
    phi V (fundamentalClass φ) = φ := by
  ext A _ hA θ
  rw [phi_spec, mem_specOfClass_iff]
  constructor
  · rintro ⟨B, hBF, ⟨e⟩⟩
    obtain ⟨hBV, hbot⟩ := hBF
    have hcomp : Bundled.of (c := L.Structure) θ.Quotient ∈ fundamentalClass φ :=
      fundamentalClass_of_embedding ⟨hBV, hbot⟩ e
    obtain ⟨_, hqbot⟩ := hcomp
    have hcom := φ.comap_mem hA (hA.quotient θ) θ.quotMk hqbot
    have heq : (⊥ : L.Congruence θ.Quotient).comap θ.quotMk = θ := by
      ext x y
      exact Language.Congruence.quotMk_eq_iff
    rwa [heq] at hcom
  · intro hθ
    have hq : (⊥ : L.Congruence θ.Quotient) ∈ φ.spec θ.Quotient (hA.quotient θ) := by
      rw [← Language.Congruence.quotCongruence_refl θ]
      exact φ.quotCongruence_mem hA (le_refl θ) hθ
    exact ⟨Bundled.of θ.Quotient, ⟨hA.quotient θ, hq⟩, ⟨Language.Embedding.refl L θ.Quotient⟩⟩

/-- Theorem 2.5(2): For any class `K ⊆ V`, `F(Φ_V(K)) = IS(K)`. -/
theorem fundamentalClass_phi [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    fundamentalClass (phi V K) = Language.classS K := by
  ext A
  simp only [mem_fundamentalClass_iff, phi_spec, mem_specOfClass_iff]
  constructor
  · rintro ⟨_, C, hCK, ⟨e⟩⟩
    exact ⟨C, hCK, ⟨e.comp (botQuotientEquiv A).symm.toEmbedding⟩⟩
  · rintro ⟨C, hCK, ⟨e⟩⟩
    have hAV : V.Models A := ((V.models_iff_mem_modelsFinEquations C).mpr (hKV hCK)).of_injective
      e.toHom e.injective
    exact ⟨hAV, C, hCK, ⟨e.comp (botQuotientEquiv A).toEmbedding⟩⟩

end CoherentConditions

/-! ### Section 2.2: `φ`-Radical Congruences -/

section Radicals

variable {L : Language.{u, v}}

section SpecRadicals

variable {A : Type w} [L.Structure A]

/-- The meet-completion `rspecCong S` of a congruence set `S ⊆ L.Congruence A`: arbitrary
infima of subsets of `S`. -/
def rspecCong (S : Set (L.Congruence A)) : Set (L.Congruence A) :=
  {θ | ∃ T ⊆ S, θ = sInf T}

/-- Definitional equality for `rspecCong`. -/
theorem rspecCong_def (S : Set (L.Congruence A)) :
    rspecCong S = {θ | ∃ T ⊆ S, θ = sInf T} := rfl

/-- Membership characterization for `rspecCong`. -/
@[simp, grind =] theorem mem_rspecCong_iff {S : Set (L.Congruence A)} {θ : L.Congruence A} :
    θ ∈ rspecCong S ↔ ∃ T ⊆ S, θ = sInf T := Iff.rfl

/-- Every element of `S` belongs to `rspecCong S`. -/
theorem subset_rspecCong (S : Set (L.Congruence A)) : S ⊆ rspecCong S :=
  fun θ hθ ↦ ⟨{θ}, Set.singleton_subset_iff.mpr hθ, sInf_singleton.symm⟩

/-- The `S`-radical `radCong S θ := sInf {ψ ∈ S | θ ≤ ψ}` of a congruence `θ`. -/
def radCong (S : Set (L.Congruence A)) (θ : L.Congruence A) : L.Congruence A :=
  sInf {ψ ∈ S | θ ≤ ψ}

/-- Definitional equality for `radCong`. -/
theorem radCong_def (S : Set (L.Congruence A)) (θ : L.Congruence A) :
    radCong S θ = sInf {ψ ∈ S | θ ≤ ψ} := rfl

/-- The `S`-nilradical `nilCong S := radCong S ⊥ = sInf S`. -/
def nilCong (S : Set (L.Congruence A)) : L.Congruence A :=
  radCong S ⊥

/-- Definitional equality for `nilCong`. -/
theorem nilCong_def (S : Set (L.Congruence A)) : nilCong S = radCong S ⊥ := rfl

/-- `nilCong S` equals `sInf S`. -/
@[simp] theorem nilCong_eq_sInf (S : Set (L.Congruence A)) : nilCong S = sInf S := by
  rw [nilCong_def, radCong_def]
  congr 1
  ext ψ
  simp [bot_le]

/-- An algebra is `S`-reduced when `nilCong S = ⊥`. -/
def IsReducedCong (S : Set (L.Congruence A)) : Prop :=
  nilCong S = ⊥

/-- Definitional equality for `IsReducedCong`. -/
theorem isReducedCong_def (S : Set (L.Congruence A)) :
    IsReducedCong S = (nilCong S = ⊥) := rfl

/-- Unfolding lemma for `IsReducedCong`. -/
@[simp, grind =] theorem isReducedCong_iff {S : Set (L.Congruence A)} :
    IsReducedCong S ↔ nilCong S = ⊥ := Iff.rfl

/-- Every congruence `θ` is contained in its `S`-radical `radCong S θ`. -/
theorem le_radCong (S : Set (L.Congruence A)) (θ : L.Congruence A) : θ ≤ radCong S θ :=
  le_sInf fun _ h ↦ h.2

/-- Monotonicity of `radCong S`. -/
theorem radCong_mono (S : Set (L.Congruence A)) {θ₁ θ₂ : L.Congruence A} (h : θ₁ ≤ θ₂) :
    radCong S θ₁ ≤ radCong S θ₂ :=
  sInf_le_sInf fun _ ⟨hS, h2⟩ ↦ ⟨hS, h.trans h2⟩

/-- Proposition 2.6(1): For `ψ ∈ S`, `θ ≤ ψ ↔ radCong S θ ≤ ψ`. -/
theorem le_iff_radCong_le {S : Set (L.Congruence A)} {ψ : L.Congruence A} (hψ : ψ ∈ S)
    (θ : L.Congruence A) :
    θ ≤ ψ ↔ radCong S θ ≤ ψ :=
  ⟨fun h ↦ sInf_le ⟨hψ, h⟩, fun h ↦ (le_radCong S θ).trans h⟩

/-- `radCong S θ` always belongs to `rspecCong S`. -/
theorem radCong_mem_rspecCong (S : Set (L.Congruence A)) (θ : L.Congruence A) :
    radCong S θ ∈ rspecCong S :=
  ⟨{ψ ∈ S | θ ≤ ψ}, fun _ h ↦ h.1, rfl⟩

/-- `radCong S` fixes every element of `rspecCong S`. -/
theorem radCong_eq_self_of_mem {S : Set (L.Congruence A)} {θ : L.Congruence A}
    (hθ : θ ∈ rspecCong S) : radCong S θ = θ := by
  obtain ⟨T, hTS, rfl⟩ := hθ
  refine le_antisymm ?_ (le_radCong S (sInf T))
  exact le_sInf fun ψ hψ ↦ sInf_le ⟨hTS hψ, sInf_le hψ⟩

/-- Proposition 2.6(2): `radCong S` is a closure operator on `L.Congruence A`. -/
def radClosureOp (S : Set (L.Congruence A)) : ClosureOperator (L.Congruence A) :=
  ClosureOperator.mk' (radCong S) (fun _ _ h ↦ radCong_mono S h) (le_radCong S) fun θ ↦
    (radCong_eq_self_of_mem (radCong_mem_rspecCong S θ)).le

/-- Evaluation of `radClosureOp S`. -/
@[simp] theorem radClosureOp_apply (S : Set (L.Congruence A)) (θ : L.Congruence A) :
    radClosureOp S θ = radCong S θ := rfl

/-- Idempotence of `radCong S`. -/
@[simp] theorem radCong_idem (S : Set (L.Congruence A)) (θ : L.Congruence A) :
    radCong S (radCong S θ) = radCong S θ :=
  (radClosureOp S).idempotent θ

/-- Proposition 2.6(3): The closed elements of `radClosureOp S` are precisely `rspecCong S`. -/
@[simp, grind =] theorem radClosureOp_isClosed_iff (S : Set (L.Congruence A))
    {θ : L.Congruence A} :
    (radClosureOp S).IsClosed θ ↔ θ ∈ rspecCong S :=
  ⟨fun h ↦ h ▸ radCong_mem_rspecCong S θ, fun h ↦ radCong_eq_self_of_mem h⟩

/-- Iterated radical `radCong (rspecCong S) θ` equals `radCong S θ`. -/
@[simp] theorem radCong_rspecCong (S : Set (L.Congruence A)) (θ : L.Congruence A) :
    radCong (rspecCong S) θ = radCong S θ := by
  refine le_antisymm ?_ ?_
  · exact sInf_le_sInf fun ψ ⟨hS, hθ⟩ ↦ ⟨subset_rspecCong S hS, hθ⟩
  · refine le_sInf fun ψ ⟨hψ, hθ⟩ ↦ ?_
    obtain ⟨T, hTS, rfl⟩ := hψ
    exact le_sInf fun γ hγ ↦ sInf_le ⟨hTS hγ, hθ.trans (sInf_le hγ)⟩

/-- `rspecCong S` is closed under arbitrary infima. -/
theorem sInf_mem_rspecCong {S : Set (L.Congruence A)} {T : Set (L.Congruence A)}
    (hT : T ⊆ rspecCong S) :
    sInf T ∈ rspecCong S := by
  rw [← radClosureOp_isClosed_iff, ClosureOperator.isClosed_iff]
  change radCong S (sInf T) = sInf T
  refine le_antisymm ?_ (le_radCong _ _)
  exact le_sInf fun ψ hψT ↦ by
    have hψ := radCong_eq_self_of_mem (hT hψT)
    rw [← hψ]
    exact radCong_mono _ (sInf_le hψT)

end SpecRadicals

section CoherentRadicals

variable {V : L.Variety}

/-- `φ`-radical congruences `RSpec^φ A` of a `V`-algebra `A`. -/
def rspec (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : Set (L.Congruence A) :=
  rspecCong (φ.spec A hA)

/-- Definitional equality for `rspec`. -/
theorem rspec_def (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : rspec φ hA = rspecCong (φ.spec A hA) := rfl

/-- `φ`-radical `rad^φ θ` of a congruence `θ`. -/
def rad (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) (θ : L.Congruence A) : L.Congruence A :=
  radCong (φ.spec A hA) θ

/-- Definitional equality for `rad`. -/
theorem rad_def (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) (θ : L.Congruence A) :
    rad φ hA θ = radCong (φ.spec A hA) θ := rfl

/-- `φ`-nilradical `nil^φ A := rad^φ ⊥`. -/
def nil (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : L.Congruence A :=
  nilCong (φ.spec A hA)

/-- Definitional equality for `nil`. -/
theorem nil_def (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : nil φ hA = nilCong (φ.spec A hA) := rfl

/-- `φ`-reduction `red^φ A := A / nil^φ A`. -/
def red (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : Type w :=
  (nil φ hA).Quotient

instance red.instStructure (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : L.Structure (red φ hA) :=
  inferInstanceAs (L.Structure (nil φ hA).Quotient)

/-- `A` is `φ`-reduced if `nil^φ A = ⊥`. -/
def IsReduced (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : Prop :=
  IsReducedCong (φ.spec A hA)

/-- Definitional equality for `IsReduced`. -/
theorem isReduced_def (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) : IsReduced φ hA = IsReducedCong (φ.spec A hA) := rfl

/-- Lemma 2.7: For `ψ ≤ θ`, `(rad^φ θ) / ψ = rad^φ (θ / ψ)`. -/
theorem quotCongruence_rad (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) {ψ θ : L.Congruence A} (hle : ψ ≤ θ) :
    Language.Congruence.quotCongruence (hle.trans (le_radCong (φ.spec A hA) θ)) =
      rad φ (hA.quotient ψ) (Language.Congruence.quotCongruence hle) := by
  ext q₁ q₂
  induction q₁ using Language.Congruence.induction_on with | h x
  induction q₂ using Language.Congruence.induction_on with | h y
  simp only [Language.Congruence.quotCongruence_toQuotient, rad_def,
    Language.Congruence.sInf_rel, radCong_def]
  constructor
  · intro h η hη
    rcases hη with ⟨hηSpec, hqle⟩
    have hcom : η.comap ψ.quotMk ∈ φ.spec A hA :=
      φ.comap_mem hA (hA.quotient ψ) ψ.quotMk hηSpec
    have hθle : θ ≤ η.comap ψ.quotMk := fun a b hab ↦ by
      have h' := (Language.Congruence.quotCongruence_quotMk hle a b).mpr hab
      exact hqle h'
    exact h (η.comap ψ.quotMk) ⟨hcom, hθle⟩
  · intro h γ hγ
    rcases hγ with ⟨hγSpec, hθγ⟩
    have hψγ : ψ ≤ γ := hle.trans hθγ
    have hqSpec : Language.Congruence.quotCongruence hψγ ∈
        φ.spec ψ.Quotient (hA.quotient ψ) :=
      φ.quotCongruence_mem hA hψγ hγSpec
    have hle' : Language.Congruence.quotCongruence hle ≤
        Language.Congruence.quotCongruence hψγ := by
      intro q₃ q₄ hq
      induction q₃ using Language.Congruence.induction_on with | h a
      induction q₄ using Language.Congruence.induction_on with | h b
      rw [Language.Congruence.quotCongruence_toQuotient] at hq ⊢
      exact hθγ hq
    exact (Language.Congruence.quotCongruence_toQuotient hψγ x y).mp
      (h (Language.Congruence.quotCongruence hψγ) ⟨hqSpec, hle'⟩)

/-- Corollary 2.8: `rad^φ θ = π_θ⁻¹(nil^φ (A/θ))`. -/
theorem rad_eq_comap_nil (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) (θ : L.Congruence A) :
    rad φ hA θ = (nil φ (hA.quotient θ)).comap θ.quotMk := by
  have h := quotCongruence_rad φ hA (le_refl θ)
  rw [Language.Congruence.quotCongruence_refl] at h
  ext x y
  have hx := Language.Congruence.quotCongruence_quotMk (le_radCong (φ.spec A hA) θ) x y
  rw [rad_def, ← hx, h, nil_def, nilCong_def, rad_def, Language.Congruence.comap_rel]

/-- Theorem 2.9: The radical coherent condition `√φ` assigning `RSpec^φ A` to each `A ∈ V`. -/
def radical (φ : CoherentCondition.{u, v, w} V) : CoherentCondition.{u, v, w} V where
  spec A _ hA := rspec φ hA
  comap_mem := by
    intro A B _ _ hA hB h θ hθ
    obtain ⟨T, hT, rfl⟩ := hθ
    refine ⟨Language.Congruence.comap h '' T, ?_, ?_⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact φ.comap_mem hA hB h (hT hψ)
    · rw [Language.Congruence.comap_sInf]
      simp [sInf_image]
  quotCongruence_mem := by
    intro A _ hA θ ψ hle hψ
    have heq : rad φ hA ψ = ψ := radCong_eq_self_of_mem hψ
    have hq := quotCongruence_rad φ hA hle
    have hleft : Language.Congruence.quotCongruence (hle.trans (le_radCong (φ.spec A hA) ψ)) =
        Language.Congruence.quotCongruence hle := by
      ext q₁ q₂
      induction q₁ using Language.Congruence.induction_on with | h x
      induction q₂ using Language.Congruence.induction_on with | h y
      simp only [Language.Congruence.quotCongruence_toQuotient]
      exact (congrArg (fun c : L.Congruence A ↦ c x y) heq).to_iff
    rw [hleft] at hq
    rw [hq]
    exact radCong_mem_rspecCong _ _

/-- Evaluation of `(radical φ).spec`. -/
@[simp] theorem radical_spec (φ : CoherentCondition.{u, v, w} V) (A : Type w) [L.Structure A]
    (hA : V.Models A) : (radical φ).spec A hA = rspec φ hA := rfl

/-- Taking the radical twice yields the same coherent condition: `√(√φ) = √φ`. -/
@[simp] theorem radical_radical (φ : CoherentCondition.{u, v, w} V) :
    radical (radical φ) = radical φ := by
  ext A _ hA θ
  rw [radical_spec, radical_spec, rspec_def, rspec_def, mem_rspecCong_iff]
  refine ⟨fun ⟨T, hT, hθ⟩ ↦ hθ ▸ sInf_mem_rspecCong hT,
    fun h ↦ ⟨{θ}, Set.singleton_subset_iff.mpr h, sInf_singleton.symm⟩⟩

/-- `θ` is `φ`-radical iff `A/θ` is `φ`-reduced. -/
theorem mem_rspec_iff_isReduced (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A]
    (hA : V.Models A) (θ : L.Congruence A) :
    θ ∈ rspec φ hA ↔ IsReduced φ (hA.quotient θ) := by
  constructor
  · intro hθ
    rw [isReduced_def, isReducedCong_iff]
    have heq := rad_eq_comap_nil φ hA θ
    rw [rad_def, radCong_eq_self_of_mem hθ] at heq
    ext q₁ q₂
    induction q₁ using Language.Congruence.induction_on with | h x
    induction q₂ using Language.Congruence.induction_on with | h y
    simp only [Language.Congruence.bot_rel, Language.Congruence.toQuotient_eq_iff]
    constructor
    · intro hxy
      change (nil φ (hA.quotient θ)).comap θ.quotMk x y at hxy
      rwa [heq]
    · intro hxy
      have h' : (nil φ (hA.quotient θ)).comap θ.quotMk x y := by
        rw [← heq]
        exact hxy
      exact h'
  · intro hred
    rw [isReduced_def, isReducedCong_iff] at hred
    have heq := rad_eq_comap_nil φ hA θ
    rw [nil_def, hred] at heq
    have hbot : (⊥ : L.Congruence θ.Quotient).comap θ.quotMk = θ := by
      ext x y
      exact Language.Congruence.quotMk_eq_iff
    rw [hbot, rad_def] at heq
    rw [← heq]
    exact radCong_mem_rspecCong _ _

/-- The fundamental class `F(√φ)` equals the class of `φ`-reduced `V`-algebras. -/
theorem mem_fundamentalClass_radical_iff_isReduced (φ : CoherentCondition.{u, v, w} V)
    {A : Bundled.{w} L.Structure} :
    A ∈ fundamentalClass (radical φ) ↔ ∃ hA : V.Models A, IsReduced φ hA := by
  rw [mem_fundamentalClass_iff]
  refine exists_congr fun hA ↦ ?_
  rw [radical_spec, rspec_def, mem_rspecCong_iff]
  constructor
  · rintro ⟨T, hT, hbot⟩
    rw [isReduced_def, isReducedCong_iff, nilCong_eq_sInf]
    exact le_antisymm (by rw [hbot]; exact sInf_le_sInf fun ψ hψ ↦ hT hψ) bot_le
  · intro hred
    rw [isReduced_def, isReducedCong_iff, nilCong_eq_sInf] at hred
    exact ⟨φ.spec A hA, Set.Subset.rfl, hred.symm⟩

/-- Every algebra in `F(√φ)` is isomorphic to the `φ`-reduction of some `V`-algebra. -/
theorem mem_fundamentalClass_radical_iff_exists_red [L.IsAlgebraic]
    (φ : CoherentCondition.{u, v, w} V) {B : Bundled.{w} L.Structure} :
    B ∈ fundamentalClass (radical φ) ↔
      ∃ (A : Bundled.{w} L.Structure) (hA : V.Models A), Nonempty (B ≃[L] red φ hA) := by
  constructor
  · intro hB
    obtain ⟨hBV, hred⟩ := (mem_fundamentalClass_radical_iff_isReduced φ).mp hB
    have hnil : nil φ hBV = ⊥ := isReducedCong_iff.mp hred
    let e0 : (nil φ hBV).Quotient ≃[L] (⊥ : L.Congruence B).Quotient :=
      Language.Equiv.ofBijective
        ((nil φ hBV).lift (⊥ : L.Congruence B).quotMk fun x y hxy ↦ by
          rw [hnil] at hxy; simpa using hxy)
        ⟨(Language.Congruence.injective_lift_iff _).mpr (by ext x y; simp [hnil]),
         (Language.Congruence.surjective_lift_iff _).mpr
           (Language.Congruence.quotMk_surjective _)⟩
    exact ⟨B, hBV, ⟨e0.symm.comp (botQuotientEquiv B).symm⟩⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    have hred : nil φ hA ∈ rspec φ hA := by
      rw [rspec_def, nil_def, nilCong_def]
      exact radCong_mem_rspecCong _ _
    exact (mem_fundamentalClass_iff_exists_quotient (φ := radical φ)).mpr
      ⟨A, hA, nil φ hA, hred, ⟨e⟩⟩

/-- Theorem 2.10: For `φ = Φ_V(K)` with `K ⊆ V`, `F(√φ) = ISP(K)`. -/
theorem fundamentalClass_radical_phi [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    fundamentalClass (radical (phi V K)) = classISP K := by
  ext A
  simp only [mem_fundamentalClass_iff, radical_spec, rspec_def, phi_spec]
  constructor
  · rintro ⟨_, hbot⟩
    have hnil : nilCong (specOfClass K A) = ⊥ :=
      le_antisymm (by rw [nilCong_def, radCong_eq_self_of_mem hbot]) bot_le
    let φhom : A →[L] ∀ θ : specOfClass K A, θ.1.Quotient :=
      Language.Hom.pi fun θ ↦ θ.1.quotMk
    have hker : Language.Congruence.ker φhom = ⊥ := by
      rw [← hnil, nilCong_eq_sInf]
      ext x y
      simp only [Language.Congruence.ker_rel, funext_iff, φhom, Language.Hom.pi_apply,
        Language.Congruence.quotMk_eq_iff, Subtype.forall, Language.Congruence.sInf_rel]
    have hinj : Function.Injective φhom :=
      (Language.Congruence.ker_eq_bot_iff φhom).mp hker
    let e₁ : A ↪[L] ∀ θ : specOfClass K A, θ.1.Quotient := Language.Embedding.ofInjective hinj
    have hpick : ∀ θ : specOfClass K A, ∃ C : Bundled.{w} L.Structure, C ∈ K ∧
        Nonempty (θ.1.Quotient ↪[L] C) := fun θ ↦ θ.2
    choose fam hfamK hemb using hpick
    let emb (θ : specOfClass K A) : θ.1.Quotient ↪[L] fam θ := Classical.choice (hemb θ)
    let e₂ : (∀ θ : specOfClass K A, θ.1.Quotient) ↪[L] ∀ θ : specOfClass K A, fam θ :=
      { toFun := fun f θ ↦ emb θ (f θ)
        inj' := fun f g hfg ↦ funext fun θ ↦ (emb θ).injective (congr_fun hfg θ)
        map_fun' := fun {n} fn xs ↦ funext fun θ ↦ (emb θ).map_fun fn (fun i ↦ xs i θ)
        map_rel' := fun {_} r _ ↦ isEmptyElim r }
    refine ⟨Bundled.of (∀ θ : specOfClass K A, fam θ),
      ⟨specOfClass K A, fam, hfamK, ⟨Language.Equiv.refl L _⟩⟩, ⟨e₂.comp e₁⟩⟩
  · rintro ⟨C, ⟨ι, fam, hfamK, ⟨eC⟩⟩, ⟨eA⟩⟩
    have hAV : V.Models A := by
      have hfamV : ∀ i, V.Models (fam i) :=
        fun i ↦ (V.models_iff_mem_modelsFinEquations (fam i)).mpr (hKV (hfamK i))
      exact ((Language.Variety.Models.pi hfamV).of_equiv eC.symm).of_injective
        eA.toHom eA.injective
    refine ⟨hAV, ?_⟩
    let φhom : A →[L] ∀ i : ι, fam i := eC.toHom.comp eA.toHom
    let proj : ∀ i : ι, A →[L] fam i := fun i ↦ (Language.Hom.proj L (fun j ↦ fam j) i).comp φhom
    let T : Set (L.Congruence A) := Set.range fun i ↦ Language.Congruence.ker (proj i)
    refine ⟨T, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [mem_specOfClass_iff]
      exact ⟨fam i, hfamK i, ⟨Language.Congruence.kerLiftEmbedding (proj i)⟩⟩
    · ext x y
      simp only [Language.Congruence.bot_rel, Language.Congruence.sInf_rel, T, Set.mem_range,
        forall_exists_index, forall_apply_eq_imp_iff, Language.Congruence.ker_rel, proj,
        Language.Hom.comp_apply, Language.Hom.proj_apply]
      constructor
      · rintro rfl _
        rfl
      · intro h
        exact eA.injective (eC.injective (funext fun i ↦ h i))

/-- Theorem 2.10: `√(Φ_V(K)) = Φ_V(ISP(K))`. -/
theorem radical_phi_eq_phi_classISP [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    (radical (phi V K) : CoherentCondition.{u, v, w} V) = phi V (classISP K) := by
  rw [← phi_fundamentalClass (radical (phi V K)), fundamentalClass_radical_phi V hKV]

/-- Corollary 2.11: TFAE characterization of radical coherent conditions. -/
theorem radicalCharacterization_tfae [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) :
    List.TFAE
      [∃ ψ : CoherentCondition.{u, v, w} V, φ = radical ψ,
       Language.classP (fundamentalClass φ) ⊆ fundamentalClass φ,
       ∀ (A : Type w) [L.Structure A] (hA : V.Models A) (S : Set (L.Congruence A)),
         S ⊆ φ.spec A hA → sInf S ∈ φ.spec A hA] := by
  tfae_have 1 → 2 := by
    rintro ⟨ψ, rfl⟩
    have hF : fundamentalClass (radical ψ) = classISP (fundamentalClass ψ) := by
      nth_rw 1 [← phi_fundamentalClass ψ]
      exact fundamentalClass_radical_phi V (fundamentalClass_subset_models ψ)
    rw [hF]
    exact (classP_classISP _).subset
  tfae_have 2 → 1 := by
    intro hP
    refine ⟨φ, ?_⟩
    rw [← phi_fundamentalClass φ]
    have hK := fundamentalClass_subset_models φ
    have heq : classISP (fundamentalClass φ) = fundamentalClass φ := by
      refine Set.Subset.antisymm ?_ (subset_classISP _)
      rw [classISP_def]
      calc
        Language.classS (Language.classP (fundamentalClass φ)) ⊆
            Language.classS (fundamentalClass φ) := Language.classS_mono hP
        _ = fundamentalClass φ := classS_fundamentalClass φ
    rw [radical_phi_eq_phi_classISP V hK, heq, phi_fundamentalClass]
  tfae_have 1 → 3 := by
    rintro ⟨ψ, rfl⟩ A _ hA S hS
    exact sInf_mem_rspecCong hS
  tfae_have 3 → 1 := by
    intro hInf
    refine ⟨φ, ?_⟩
    ext A _ hA θ
    rw [radical_spec, rspec_def, mem_rspecCong_iff]
    exact ⟨fun h ↦ ⟨{θ}, Set.singleton_subset_iff.mpr h, sInf_singleton.symm⟩,
      fun ⟨S, hS, hθ⟩ ↦ hθ ▸ hInf A hA S hS⟩
  tfae_finish

end CoherentRadicals

end Radicals

end Papers.arxiv_2510_23647
