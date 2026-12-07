module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.OrthogonalBipartiteBases
public import PaperLib.Algebra.EvolutionAlgebra.UniqueBasis

import PaperLib.Algebra.EvolutionAlgebra.Automorphism
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness of Natural Bases and Property `m`-LI

This module formalizes the uniqueness and `m`-LI theory of Section 4.3 (`main.tex` lines
1132–1174) of Alejandro González Nevado's *Order Structures around Evolution Algebras*
(`arXiv:2505.01444v1`) under standard Lean axioms: unique natural bases up to permutation and
nonzero scalar rescaling (Definition 89), the `2`-LI characterization (Theorem 90
and Proposition 92), Elduque–Labra's uniqueness theorem for perfect evolution algebras, and the
`m`-LI invariant and its characterization of perfection (Corollary 96). Left-multiplication
ramification (`main.tex` lines 1178–1204) is formalized in
`Papers.arxiv_2505_01444.LeftRamification`.

## Main declarations

- **Unique natural bases (Definition 89)**: `IsMonomialBasisEquiv`,
  `HasUniqueNaturalBasis`, `diagMatrix_hasUniqueNaturalBasis`,
  `diagMatrix_fin2_rat_aut_vs_monomial`.
- **Theorem 90, `2`-LI, and field-cardinality sharpness**: `HasPropTwoLI`,
  `HasPropTwoLI.forall_basis`, `hasUniqueNaturalBasis_of_hasPropTwoLI`,
  `hasPropTwoLI_of_exists_naturalBasis_twoLI`, `hasPropTwoLI_of_hasUniqueNaturalBasis`,
  `zmod2UniqueNonTwoLIMatrix`, `zmod3UniqueNonTwoLIMatrix`,
  `not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod2`,
  `not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod3`.
- **Perfect evolution algebras and `m`-LI (lines 1156–1174)**:
  `hasUniqueNaturalBasis_of_isPerfect`, `HasPropMLI`, `cor1172_idempotent_scalar_repaired`,
  `cor1172_literal_idempotent_witness`, `isPerfect_iff_hasPropMLI`.

## Source correspondence

- `main.tex`, Section 4.3 (lines 1132–1174):
  - Definition 89 (lines 1134–1136), Theorem 90 & Proposition 92 (lines
    1140–1154), Elduque–Labra Theorem 4.4 (lines 1156–1162), Definition `m`LI & Corollary 96
    (lines 1166–1174).

## Formalization notes

- **Definition 89 (line 1134)**: `Aut_K(A)` denotes algebra automorphisms (which on
  `OfMatrix (diagMatrix (Fin 2) ℚ)` is isomorphic to `S_2` of order `2`), whereas
  `S_n ⋉ (Kˣ)^n` is the linear monomial group inside `GL_K(A)` acting on natural bases; we
  formalize `HasUniqueNaturalBasis` via monomial equivalence of natural bases and exhibit the
  distinction on `OfMatrix (diagMatrix (Fin 2) ℚ)`.
- **Theorem 90 (`→`) & Proposition 92 (`→`) (lines 1140–1154)**: while `2`LI implies a
  unique natural basis over every field, the converse requires `|K| ≥ 4`
  (`∃ t : K, t ≠ 0 ∧ t^2 ≠ 1`): over `ℤ₂` (`!![1, 0; 1, 0]`) and `ℤ₃` (`!![1, 0; -1, 0]`), the
  resulting 2D non-degenerate evolution algebras have a unique natural basis yet fail `2`LI.
- **Corollary 96 (line 1173)**: under `2`LI, a natural idempotent exists iff the unique
  natural basis contains a *scalar* idempotent `e^2 = k e` (`k ≠ 0`), rather than a literal
  idempotent `e^2 = e` (counterexample `OfMatrix !![2, 0; 0, 3]` over `ℚ`).
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2505_01444

/-! ### 1. Monomial equivalence of bases and unique natural bases (`main.tex` L1132–1136) -/

section UniqueNaturalBasis

section Def89
variable {ι K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Two bases `b` and `c` indexed by `ι` are monomially equivalent if `c` is obtained from `b`
by a permutation `σ : Equiv.Perm ι` and unit scalings `t : ι → Kˣ`. -/
abbrev IsMonomialBasisEquiv (b c : Module.Basis ι K A) : Prop :=
  EvolutionAlgebra.IsMonomialBasisEquiv b c

theorem isMonomialBasisEquiv_def (b c : Module.Basis ι K A) :
    IsMonomialBasisEquiv b c =
      (∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i : ι, c i = (t i : K) • b (σ i)) := by rfl

@[grind =] theorem isMonomialBasisEquiv_iff (b c : Module.Basis ι K A) :
    IsMonomialBasisEquiv b c ↔
      ∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i : ι, c i = (t i : K) • b (σ i) := Iff.rfl

theorem IsMonomialBasisEquiv.refl (b : Module.Basis ι K A) : IsMonomialBasisEquiv b b :=
  ⟨1, 1, fun _ ↦ by simp⟩

theorem IsMonomialBasisEquiv.symm {b c : Module.Basis ι K A} (h : IsMonomialBasisEquiv b c) :
    IsMonomialBasisEquiv c b := by
  rcases h with ⟨σ, t, hbc⟩
  refine ⟨σ.symm, fun j ↦ (t (σ.symm j))⁻¹, fun j ↦ ?_⟩
  have h1 := hbc (σ.symm j)
  rw [Equiv.apply_symm_apply] at h1
  dsimp only
  rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem IsMonomialBasisEquiv.trans {b c d : Module.Basis ι K A}
    (h1 : IsMonomialBasisEquiv b c) (h2 : IsMonomialBasisEquiv c d) :
    IsMonomialBasisEquiv b d := by
  rcases h1 with ⟨σ₁, t₁, hbc⟩
  rcases h2 with ⟨σ₂, t₂, hcd⟩
  refine ⟨σ₂.trans σ₁, fun i ↦ t₂ i * t₁ (σ₂ i), fun i ↦ ?_⟩
  rw [hcd i, hbc (σ₂ i), smul_smul, Units.val_mul, Equiv.trans_apply]

end Def89

section UniqueDef
variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A finite-dimensional evolution algebra `A` over `K` has a unique natural basis if it admits a
natural basis of dimension `n = Module.finrank K A` and any two natural bases indexed by `Fin n`
are monomially equivalent. -/
abbrev HasUniqueNaturalBasis : Prop :=
  FiniteDimensional K A ∧ EvolutionAlgebra.IsEvolutionAlgebra K A ∧
    EvolutionAlgebra.HasUniqueNaturalBasis K A

theorem hasUniqueNaturalBasis_def :
    HasUniqueNaturalBasis K A =
      (FiniteDimensional K A ∧ EvolutionAlgebra.IsEvolutionAlgebra K A ∧
        ∀ (b c : Module.Basis (Fin (Module.finrank K A)) K A),
          EvolutionAlgebra.IsNaturalBasis b → EvolutionAlgebra.IsNaturalBasis c →
          IsMonomialBasisEquiv b c) := by rfl

@[grind =] theorem hasUniqueNaturalBasis_iff :
    HasUniqueNaturalBasis K A ↔
      FiniteDimensional K A ∧ EvolutionAlgebra.IsEvolutionAlgebra K A ∧
        ∀ (b c : Module.Basis (Fin (Module.finrank K A)) K A),
          EvolutionAlgebra.IsNaturalBasis b → EvolutionAlgebra.IsNaturalBasis c →
          IsMonomialBasisEquiv b c := Iff.rfl

end UniqueDef

/-- `OfMatrix (diagMatrix (Fin n) K)` has a unique natural basis over every field `K`. -/
theorem diagMatrix_hasUniqueNaturalBasis (n : ℕ) (K : Type*) [Field K] :
    HasUniqueNaturalBasis K
      (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin n) K)) := by
  have : FiniteDimensional K
      (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin n) K)) :=
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis _)
  refine ⟨this, EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, fun b c hb hc ↦ ?_⟩
  exact EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc
    EvolutionAlgebra.isPerfect_ofMatrix_diagMatrix

/-- Discrepancy witness for Definition 89: on `A = OfMatrix (diagMatrix (Fin 2) ℚ)`, `A` has
a unique natural basis, `Aut_ℚ(A)` is isomorphic to `Equiv.Perm (Fin 2)` (finite of cardinality
`2`), whereas the linear monomial group `Equiv.Perm (Fin 2) × (Fin 2 → ℚˣ)` is infinite. -/
theorem diagMatrix_fin2_rat_aut_vs_monomial :
    let A := EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)
    HasUniqueNaturalBasis ℚ A ∧
      Nonempty ((A ≃ₙₐ[ℚ] A) ≃* Equiv.Perm (Fin 2)) ∧
      Nat.card (A ≃ₙₐ[ℚ] A) = 2 ∧
      Infinite (Equiv.Perm (Fin 2) × (Fin 2 → ℚˣ)) := by
  intro A
  refine ⟨diagMatrix_hasUniqueNaturalBasis 2 ℚ, ⟨EvolutionAlgebra.diagMatrixAutEquivPerm⟩, ?_, ?_⟩
  · rw [Nat.card_congr EvolutionAlgebra.diagMatrixAutEquivPerm.toEquiv, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  · have : Infinite ℚˣ := Infinite.of_injective
      (fun n : ℕ ↦ Units.mk0 ((n : ℚ) + 1) (by positivity))
      (fun a b h ↦ by
        have hv : ((a : ℚ) + 1) = (b : ℚ) + 1 := congrArg Units.val h
        exact Nat.cast_injective (add_right_cancel hv))
    infer_instance

end UniqueNaturalBasis

/-! ### 2. Property `2`-LI, Theorem 90, and small-field sharpness (`main.tex` L1140–1154) -/

section PropertyTwoLI

private lemma linearIndependent_pair_iff {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {u v : A} :
    LinearIndependent K ![u, v] ↔ ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have hsum : ∑ i : Fin 2, ![a, b] i • ![u, v] i = 0 := by
      rw [Fin.sum_univ_two]; exact hab
    exact ⟨by simpa using h ![a, b] hsum 0, by simpa using h ![a, b] hsum 1⟩
  · intro h c hc i
    rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := h (c 0) (c 1) hc
    fin_cases i <;> assumption

private lemma linearIndependent_bool_iff_fin2 {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {u v : A} :
    LinearIndependent K (fun p : Bool ↦ if p then u else v) ↔
      LinearIndependent K ![u, v] := by
  rw [Fintype.linearIndependent_iff, linearIndependent_pair_iff]
  constructor
  · intro h a b hab
    have hsum : ∑ p : Bool, (if p then a else b) • (if p then u else v) = 0 := by
      simpa [Fintype.sum_bool] using hab
    have hc := h (fun p ↦ if p then a else b) hsum
    exact ⟨by simpa using hc true, by simpa using hc false⟩
  · intro h c hc p
    rw [Fintype.sum_bool] at hc
    obtain ⟨ht, hf⟩ := h (c true) (c false) hc
    cases p <;> assumption

section TwoLIDefs

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- An evolution algebra `A` has property `2`LI if for every natural basis `b` and every pair of
distinct basis vectors `b i, b j`, their squares `b i * b i` and `b j * b j` are linearly
independent. -/
abbrev HasPropTwoLI : Prop :=
  ∀ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b →
    EvolutionAlgebra.HasProperty2LI b

theorem hasPropTwoLI_def :
    HasPropTwoLI K A =
      (∀ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b →
        EvolutionAlgebra.HasProperty2LI b) := by rfl

theorem hasPropTwoLI_iff :
    HasPropTwoLI K A ↔
      ∀ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b →
        ∀ i j : s, i ≠ j → LinearIndependent K ![b i * b i, b j * b j] := by
  simp only [HasPropTwoLI, EvolutionAlgebra.hasProperty2LI_iff, linearIndependent_bool_iff_fin2]

end TwoLIDefs

theorem HasPropTwoLI.forall_basis {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (h2 : HasPropTwoLI K A) {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) {i j : ι} (hij : i ≠ j) :
    LinearIndependent K ![b i * b i, b j * b j] := by
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  let b' : Module.Basis (Set.range b) K A := b.reindex e
  have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun u v huv ↦ by
    simp only [b', Module.Basis.reindex_apply]
    exact hb _ _ (e.symm.injective.ne huv)
  have hli := h2 (Set.range b) b' hb' (e i) (e j) (e.injective.ne hij)
  simpa [b', e] using linearIndependent_bool_iff_fin2.mp hli

section TheoremCProofs

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma three_lt_enatCard_of_exists_sq_ne_one {F : Type*} [Field F]
    (ht : ∃ t : F, t ≠ 0 ∧ t ^ 2 ≠ 1) : 3 < ENat.card F := by
  classical
  obtain ⟨t, ht0, ht2⟩ := ht
  have ht1 : t ≠ 1 := fun h ↦ ht2 (by simp [h])
  have htm1 : t ≠ -1 := fun h ↦ ht2 (by simp [h])
  have hfour_le : ∀ s : Finset F, s.card = 4 → 3 < ENat.card F := fun s hcard ↦ by
    have hle : ENat.card (s : Set F) ≤ ENat.card F :=
      ENat.card_le_card_of_injective Subtype.val_injective
    have hs : ENat.card (s : Set F) = 4 := by
      rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
      norm_num
    rw [hs] at hle
    exact lt_of_lt_of_le (by norm_num) hle
  by_cases h2 : (1 : F) = -1
  · have htp1_0 : t + 1 ≠ 0 := fun h ↦ htm1 (eq_neg_of_add_eq_zero_left h)
    have htp1_1 : t + 1 ≠ 1 := fun h ↦ ht0 (add_eq_right.mp h)
    have htp1_t : t + 1 ≠ t := fun h ↦ one_ne_zero (add_eq_left.mp h)
    let s : Finset F := {0, 1, t, t + 1}
    have hcard : s.card = 4 := by
      simp [s, ht0.symm, ht1.symm, htp1_0.symm, htp1_1.symm, htp1_t.symm,
        zero_ne_one]
    exact hfour_le s hcard
  · let s : Finset F := {0, 1, -1, t}
    have hcard : s.card = 4 := by
      simp [s, ht0.symm, ht1.symm, htm1.symm, h2, zero_ne_one]
    exact hfour_le s hcard

/-- Theorem 90 (`←`) and Proposition 92 (`←`): if a finite-dimensional evolution algebra
`A` over `K` has property `2`LI, then `A` has a unique natural basis. -/
theorem hasUniqueNaturalBasis_of_hasPropTwoLI [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) (h2 : HasPropTwoLI K A) :
    HasUniqueNaturalBasis K A := by
  obtain ⟨s, b, hb⟩ := hev
  have : Finite s := Module.Finite.finite_basis b
  exact ⟨‹_›, ⟨s, b, hb⟩, EvolutionAlgebra.HasUniqueNaturalBasis.of_hasProperty2LI b hb (h2 s b hb)⟩

/-- Theorem 90 (`←` consistency): if a finite-dimensional evolution algebra `A` admits a
natural basis `b` whose distinct basis squares are pairwise linearly independent, then *every*
natural basis of `A` has this property (`HasPropTwoLI K A`). -/
theorem hasPropTwoLI_of_exists_naturalBasis_twoLI [FiniteDimensional K A]
    {ι : Type*} [Finite ι] (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (h2 : ∀ i j : ι, i ≠ j → LinearIndependent K ![b i * b i, b j * b j]) :
    HasPropTwoLI K A := by
  intro s c hc
  have : Finite s := Module.Finite.finite_basis c
  have h2b : EvolutionAlgebra.HasProperty2LI b := fun i j hij ↦
    linearIndependent_bool_iff_fin2.mpr (h2 i j hij)
  have huniq := EvolutionAlgebra.HasUniqueNaturalBasis.of_hasProperty2LI b hb h2b
  exact EvolutionAlgebra.hasProperty2LI_of_isMonomialBasisEquiv
    (EvolutionAlgebra.IsNaturalBasis.isMonomialBasisEquiv_of_hasUniqueNaturalBasis hb hc huniq) h2b

/-- Theorem 90 (`→`) and Proposition 92 (`→`) for fields of cardinality `≥ 4`
(`∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1`): if a finite-dimensional evolution algebra `A` over `K` has a
unique natural basis, then `A` has property `2`LI. -/
theorem hasPropTwoLI_of_hasUniqueNaturalBasis [FiniteDimensional K A]
    (ht : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) (huniq : HasUniqueNaturalBasis K A) :
    HasPropTwoLI K A := by
  intro s b hb
  have : Finite s := Module.Finite.finite_basis b
  have := Fintype.ofFinite s
  by_cases hnd : NonAssocAlgebra.IsNonDegenerate K A
  · exact (EvolutionAlgebra.hasUniqueNaturalBasis_iff_hasProperty2LI b hb hnd
      (three_lt_enatCard_of_exists_sq_ne_one ht)).mp huniq.2.2
  · by_cases hdim : 2 ≤ Module.finrank K A
    · exact absurd huniq.2.2
        (EvolutionAlgebra.not_hasUniqueNaturalBasis_and_not_hasProperty2LI_of_not_isNonDegenerate
          b hb hnd hdim).1
    · have hsub : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by
        rw [← Module.finrank_eq_card_basis b]; omega)
      exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij

end TheoremCProofs

section SmallFieldSharpness

/-- `2 × 2` structure matrix over `ℤ₂` (`e₀² = e₀`, `e₁² = e₀`) yielding a non-degenerate
evolution algebra with a unique natural basis that fails property `2`LI. -/
def zmod2UniqueNonTwoLIMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 0]

/-- `2 × 2` structure matrix over `ℤ₃` (`e₀² = e₀`, `e₁² = -e₀`) yielding a non-degenerate
evolution algebra with a unique natural basis that fails property `2`LI. -/
def zmod3UniqueNonTwoLIMatrix : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; -1, 0]

private lemma zmod2_unique_orthogonal_vectors (u v : Fin 2 → ZMod 2)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv_ne : u ≠ v)
    (horth : u 0 * v 0 + u 1 * v 1 = 0) :
    (u = ![1, 0] ∧ v = ![0, 1]) ∨ (u = ![0, 1] ∧ v = ![1, 0]) := by
  have hu_cases : u = ![1, 0] ∨ u = ![0, 1] ∨ u = ![1, 1] := by
    have h0 : u 0 = 0 ∨ u 0 = 1 := by
      generalize hx : u 0 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    have h1 : u 1 = 0 ∨ u 1 = 1 := by
      generalize hx : u 1 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exfalso; apply hu0; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
  have hv_cases : v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
    have h0 : v 0 = 0 ∨ v 0 = 1 := by
      generalize hx : v 0 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    have h1 : v 1 = 0 ∨ v 1 = 1 := by
      generalize hx : v 1 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exfalso; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
  rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl
  · exact (huv_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exfalso; revert horth; decide
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (huv_ne rfl).elim
  · exfalso; revert horth; decide
  · exfalso; revert horth; decide
  · exfalso; revert horth; decide
  · exact (huv_ne rfl).elim

/-- Field-cardinality sharpness over `ℤ₂`: `OfMatrix zmod2UniqueNonTwoLIMatrix` is a
non-degenerate evolution algebra with a unique natural basis yet fails property `2`LI. -/
theorem not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod2 :
    let A := EvolutionAlgebra.OfMatrix zmod2UniqueNonTwoLIMatrix
    HasNonDegenerateNaturalBasis (ZMod 2) A ∧
      HasUniqueNaturalBasis (ZMod 2) A ∧ ¬ HasPropTwoLI (ZMod 2) A := by
  intro A
  have hnd : HasNonDegenerateNaturalBasis (ZMod 2) A :=
    HasNonDegenerateNaturalBasis.of_basis (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix)
      (EvolutionAlgebra.isNaturalBasis_stdBasis _) fun i h0 ↦ by
        fin_cases i
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
  have hmon_std : ∀ b : Module.Basis (Fin (Module.finrank (ZMod 2) A)) (ZMod 2) A,
      EvolutionAlgebra.IsNaturalBasis b →
      IsMonomialBasisEquiv
        ((EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix).reindex
          (Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix]))) b := by
    intro b hb
    let e : Fin 2 ≃ Fin (Module.finrank (ZMod 2) A) :=
      Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix])
    let s₀ := (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix).reindex e
    have hb0_ne : b (e 0) ≠ 0 := b.ne_zero (e 0)
    have hb1_ne : b (e 1) ≠ 0 := b.ne_zero (e 1)
    have hb01_ne : b (e 0) ≠ b (e 1) := fun h ↦ e.injective.ne (by decide) (b.injective h)
    have horth : (b (e 0) : Fin 2 → ZMod 2) 0 * (b (e 1) : Fin 2 → ZMod 2) 0 +
        (b (e 0) : Fin 2 → ZMod 2) 1 * (b (e 1) : Fin 2 → ZMod 2) 1 = 0 := by
      have hmul := congrFun (hb (e 0) (e 1) (e.injective.ne (by decide))) 0
      dsimp only [A] at hmul
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two] at hmul
      simp only [zmod2UniqueNonTwoLIMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmul
      change (1 : ZMod 2) *
          ((b (e 0) : Fin 2 → ZMod 2) 0 * (b (e 1) : Fin 2 → ZMod 2) 0) +
        (1 : ZMod 2) *
          ((b (e 0) : Fin 2 → ZMod 2) 1 * (b (e 1) : Fin 2 → ZMod 2) 1) = 0 at hmul
      simpa only [one_mul] using hmul
    rcases zmod2_unique_orthogonal_vectors (b (e 0)) (b (e 1)) hb0_ne hb1_ne hb01_ne horth with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨1, fun _ ↦ 1, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · simp only [Equiv.Perm.coe_one, id_eq, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h0]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
      · simp only [Equiv.Perm.coe_one, id_eq, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h1]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
    · refine ⟨Equiv.swap (e 0) (e 1), fun _ ↦ 1, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · simp only [Equiv.swap_apply_left, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h0]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
      · simp only [Equiv.swap_apply_right, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h1]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
  have huniq : HasUniqueNaturalBasis (ZMod 2) A :=
    ⟨Module.Finite.of_basis (EvolutionAlgebra.stdBasis _),
      EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, fun b c hb hc ↦
      (hmon_std b hb).symm.trans (hmon_std c hc)⟩
  have hnot2 : ¬ HasPropTwoLI (ZMod 2) A := by
    intro h2
    have hli := linearIndependent_pair_iff.mp
      (h2.forall_basis (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix)
        (EvolutionAlgebra.isNaturalBasis_stdBasis _) (by decide : (0 : Fin 2) ≠ 1))
      1 (-1)
    have heq : (1 : ZMod 2) •
          (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0 *
            EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0) +
        (-1 : ZMod 2) •
          (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1 *
            EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1) = 0 := by
      funext j; fin_cases j
      · change (1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0) 0 +
          (-1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1) 0 = 0
        rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self]; decide
      · change (1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0) 1 +
          (-1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1) 1 = 0
        rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self]; decide
    exact one_ne_zero (hli heq).1
  exact ⟨hnd, huniq, hnot2⟩

private lemma zmod3_ne_zero_eq_one_or_two (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  fin_cases x
  · exact absurd rfl hx
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod3_unique_orthogonal_vectors (u v : Fin 2 → ZMod 3)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (horth : u 0 * v 0 - u 1 * v 1 = 0)
    (hnot_prop : ∀ c : ZMod 3, u ≠ c • v) :
    (u 1 = 0 ∧ v 0 = 0) ∨ (u 0 = 0 ∧ v 1 = 0) := by
  have hu0_v0 : u 0 * v 0 = u 1 * v 1 := sub_eq_zero.mp horth
  by_cases hu_0 : u 0 = 0
  · have hu_1 : u 1 ≠ 0 := fun h1 ↦ hu0 (by ext i; fin_cases i <;> assumption)
    have hv_1 : v 1 = 0 :=
      (mul_eq_zero.mp (by rw [hu_0, zero_mul] at hu0_v0; exact hu0_v0.symm)).resolve_left hu_1
    exact Or.inr ⟨hu_0, hv_1⟩
  · by_cases hu_1 : u 1 = 0
    · have hv_0 : v 0 = 0 :=
        (mul_eq_zero.mp (by rw [hu_1, zero_mul] at hu0_v0; exact hu0_v0)).resolve_left hu_0
      exact Or.inl ⟨hu_1, hv_0⟩
    · exfalso
      by_cases hv_0 : v 0 = 0
      · have hv_1 : v 1 = 0 :=
          (mul_eq_zero.mp (by rw [hv_0, mul_zero] at hu0_v0; exact hu0_v0.symm)).resolve_left hu_1
        exact hv0 (by ext i; fin_cases i <;> assumption)
      · have hinv2 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
        have h0 : u 0 = 1 ∨ u 0 = 2 := zmod3_ne_zero_eq_one_or_two (u 0) hu_0
        have h1 : u 1 = 1 ∨ u 1 = 2 := zmod3_ne_zero_eq_one_or_two (u 1) hu_1
        have w0 : v 0 = 1 ∨ v 0 = 2 := zmod3_ne_zero_eq_one_or_two (v 0) hv_0
        have hv_1 : v 1 ≠ 0 := fun h1 ↦ by
          rw [h1, mul_zero] at hu0_v0
          exact hu_0 ((mul_eq_zero.mp hu0_v0).resolve_right hv_0)
        have w1 : v 1 = 1 ∨ v 1 = 2 := zmod3_ne_zero_eq_one_or_two (v 1) hv_1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          rcases w0 with w0 | w0 <;> rcases w1 with w1 | w1
        all_goals first
          | (rw [h0, h1, w0, w1] at hu0_v0; revert hu0_v0; decide)
          | (apply hnot_prop (u 0 * (v 0)⁻¹); ext ⟨k, hk⟩
             rcases k with _ | _ | _
             · change u 0 = u 0 * (v 0)⁻¹ * v 0
               rw [h0, w0]; first | (rw [inv_one]; decide) | (rw [hinv2]; decide)
             · change u 1 = u 0 * (v 0)⁻¹ * v 1
               rw [h0, h1, w0, w1]; first | (rw [inv_one]; decide) | (rw [hinv2]; decide)
             · omega)

/-- Field-cardinality sharpness over `ℤ₃`: `OfMatrix zmod3UniqueNonTwoLIMatrix` is a
non-degenerate evolution algebra with a unique natural basis yet fails property `2`LI. -/
theorem not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod3 :
    let A := EvolutionAlgebra.OfMatrix zmod3UniqueNonTwoLIMatrix
    HasNonDegenerateNaturalBasis (ZMod 3) A ∧
      HasUniqueNaturalBasis (ZMod 3) A ∧ ¬ HasPropTwoLI (ZMod 3) A := by
  intro A
  classical
  have hnd : HasNonDegenerateNaturalBasis (ZMod 3) A :=
    HasNonDegenerateNaturalBasis.of_basis (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix)
      (EvolutionAlgebra.isNaturalBasis_stdBasis _) fun i h0 ↦ by
        fin_cases i
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
  have hmon_std : ∀ b : Module.Basis (Fin (Module.finrank (ZMod 3) A)) (ZMod 3) A,
      EvolutionAlgebra.IsNaturalBasis b →
      IsMonomialBasisEquiv
        ((EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix).reindex
          (Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix]))) b := by
    intro b hb
    let e : Fin 2 ≃ Fin (Module.finrank (ZMod 3) A) :=
      Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix])
    let s₀ := (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix).reindex e
    have he01 : e 0 ≠ e 1 := e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have hb0_ne : b (e 0) ≠ 0 := b.ne_zero (e 0)
    have hb1_ne : b (e 1) ≠ 0 := b.ne_zero (e 1)
    have horth : (b (e 0) : Fin 2 → ZMod 3) 0 * (b (e 1) : Fin 2 → ZMod 3) 0 -
        (b (e 0) : Fin 2 → ZMod 3) 1 * (b (e 1) : Fin 2 → ZMod 3) 1 = 0 := by
      have hmul := congrFun (hb (e 0) (e 1) he01) 0
      dsimp only [A] at hmul
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two] at hmul
      simp only [zmod3UniqueNonTwoLIMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, one_mul] at hmul
      change (b (e 0) : Fin 2 → ZMod 3) 0 * (b (e 1) : Fin 2 → ZMod 3) 0 +
        -((b (e 0) : Fin 2 → ZMod 3) 1 * (b (e 1) : Fin 2 → ZMod 3) 1) = 0 at hmul
      rwa [sub_eq_add_neg]
    have hnot_prop : ∀ c : ZMod 3, (b (e 0) : Fin 2 → ZMod 3) ≠ c • (b (e 1) : Fin 2 → ZMod 3) := by
      intro c hc
      have hlin : b (e 0) - c • b (e 1) = 0 := sub_eq_zero.mpr hc
      have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun p ↦ if p = e 0 then 1 else if p = e 1 then -c else 0)
        (by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e 0))]
          have he1_er : e 1 ∈ Finset.univ.erase (e 0) :=
            Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ he1_er]
          have hrest : ∑ p ∈ (Finset.univ.erase (e 0)).erase (e 1),
              (if p = e 0 then (1 : ZMod 3) else if p = e 1 then -c else 0) • b p = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hp1 : p ≠ e 1 := (Finset.mem_erase.mp hp).1
            have hp0 : p ≠ e 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            simp [hp0, hp1]
          simp only [hrest, add_zero, ↓reduceIte, he01.symm,
            one_smul, neg_smul, ← sub_eq_add_neg]
          exact hlin) (e 0)
      simp at h0
    rcases zmod3_unique_orthogonal_vectors (b (e 0)) (b (e 1)) hb0_ne hb1_ne horth hnot_prop with
      ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
    · have hu0_ne : (b (e 0) : Fin 2 → ZMod 3) 0 ≠ 0 :=
        fun h0 ↦ hb0_ne (funext fun j ↦ by fin_cases j <;> assumption)
      have hv1_ne : (b (e 1) : Fin 2 → ZMod 3) 1 ≠ 0 :=
        fun h1 ↦ hb1_ne (funext fun j ↦ by fin_cases j <;> assumption)
      refine ⟨1, fun p ↦ if p = e 0 then Units.mk0 _ hu0_ne else Units.mk0 _ hv1_ne, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · dsimp only [s₀]
        simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte, Units.val_mk0,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 0) : Fin 2 → ZMod 3) 0 =
            (b (e 0) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp
        · change (b (e 0) : Fin 2 → ZMod 3) 1 =
            (b (e 0) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hu1]
      · dsimp only [s₀]
        simp only [Equiv.Perm.coe_one, id_eq, he01.symm, ↓reduceIte,
          Units.val_mk0, Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 1) : Fin 2 → ZMod 3) 0 =
            (b (e 1) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hv0]
        · change (b (e 1) : Fin 2 → ZMod 3) 1 =
            (b (e 1) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp
    · have hu1_ne : (b (e 0) : Fin 2 → ZMod 3) 1 ≠ 0 :=
        fun h1 ↦ hb0_ne (funext fun j ↦ by fin_cases j <;> assumption)
      have hv0_ne : (b (e 1) : Fin 2 → ZMod 3) 0 ≠ 0 :=
        fun h0 ↦ hb1_ne (funext fun j ↦ by fin_cases j <;> assumption)
      refine ⟨Equiv.swap (e 0) (e 1),
        fun p ↦ if p = e 0 then Units.mk0 _ hu1_ne else Units.mk0 _ hv0_ne, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · dsimp only [s₀]
        simp only [Equiv.swap_apply_left, ↓reduceIte, Units.val_mk0,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 0) : Fin 2 → ZMod 3) 0 =
            (b (e 0) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hu0]
        · change (b (e 0) : Fin 2 → ZMod 3) 1 =
            (b (e 0) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp
      · dsimp only [s₀]
        simp only [Equiv.swap_apply_right, he01.symm, ↓reduceIte,
          Units.val_mk0, Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 1) : Fin 2 → ZMod 3) 0 =
            (b (e 1) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp
        · change (b (e 1) : Fin 2 → ZMod 3) 1 =
            (b (e 1) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hv1]
  have huniq : HasUniqueNaturalBasis (ZMod 3) A :=
    ⟨Module.Finite.of_basis (EvolutionAlgebra.stdBasis _),
      EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, fun b c hb hc ↦
      (hmon_std b hb).symm.trans (hmon_std c hc)⟩
  have hnot2 : ¬ HasPropTwoLI (ZMod 3) A := by
    intro h2
    have hli := linearIndependent_pair_iff.mp
      (h2.forall_basis (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix)
        (EvolutionAlgebra.isNaturalBasis_stdBasis _) (by decide : (0 : Fin 2) ≠ 1))
      1 1
    have heq : (1 : ZMod 3) •
          (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 *
            EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0) +
        (1 : ZMod 3) •
          (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 *
            EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1) = 0 := by
      funext j
      change (1 : ZMod 3) * (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 *
          EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0) j +
        (1 : ZMod 3) * (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 *
          EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1) j = 0
      rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self]
      fin_cases j <;> decide
    exact one_ne_zero (hli heq).1
  exact ⟨hnd, huniq, hnot2⟩

end SmallFieldSharpness

end PropertyTwoLI

/-! ### 3. Perfect evolution algebras, property `m`-LI, Corollary L1172 (`main.tex` L1156–1174) -/

section PerfectAndMLI

section MLIDefs

/-- An evolution algebra `A` over `K` has property `m`LI (`main.tex` line 1167) if `A` is
finite-dimensional and `m` is the largest natural number such that there exists a natural basis `b`
of `A` having `m` distinct vectors whose squares are linearly independent. -/
def HasPropMLI (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] (m : ℕ) : Prop :=
  FiniteDimensional K A ∧
    (∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
        (f : Fin m → Fin (Module.finrank K A)),
        EvolutionAlgebra.IsNaturalBasis b ∧ Function.Injective f ∧
          LinearIndependent K (fun i : Fin m ↦ b (f i) * b (f i))) ∧
      ∀ (k : ℕ) (b : Module.Basis (Fin (Module.finrank K A)) K A)
          (f : Fin k → Fin (Module.finrank K A)),
        EvolutionAlgebra.IsNaturalBasis b → Function.Injective f →
        LinearIndependent K (fun i : Fin k ↦ b (f i) * b (f i)) → k ≤ m

theorem hasPropMLI_def (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] (m : ℕ) :
    HasPropMLI K A m =
      (FiniteDimensional K A ∧
        (∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
            (f : Fin m → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b ∧ Function.Injective f ∧
              LinearIndependent K (fun i : Fin m ↦ b (f i) * b (f i))) ∧
          ∀ (k : ℕ) (b : Module.Basis (Fin (Module.finrank K A)) K A)
              (f : Fin k → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b → Function.Injective f →
            LinearIndependent K (fun i : Fin k ↦ b (f i) * b (f i)) → k ≤ m) := by rfl

@[grind =] theorem hasPropMLI_iff (K A : Type*) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (m : ℕ) :
    HasPropMLI K A m ↔
      FiniteDimensional K A ∧
        (∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
            (f : Fin m → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b ∧ Function.Injective f ∧
              LinearIndependent K (fun i : Fin m ↦ b (f i) * b (f i))) ∧
          ∀ (k : ℕ) (b : Module.Basis (Fin (Module.finrank K A)) K A)
              (f : Fin k → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b → Function.Injective f →
            LinearIndependent K (fun i : Fin k ↦ b (f i) * b (f i)) → k ≤ m := Iff.rfl

end MLIDefs

section MLITheorems

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Elduque–Labra Theorem 4.4 (`main.tex` line 1160): every finite-dimensional perfect evolution
algebra has a unique natural basis. -/
theorem hasUniqueNaturalBasis_of_isPerfect [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) (hperf : NonAssocAlgebra.IsPerfect K A) :
    HasUniqueNaturalBasis K A :=
  ⟨‹_›, hev, fun b c hb hc ↦
    EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc hperf⟩

/-- Corollary L1172 (second part): a finite-dimensional evolution algebra `A` of dimension `n` is
perfect (`A^2 = A`) if and only if `A` has property `n`LI. -/
theorem isPerfect_iff_hasPropMLI [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    NonAssocAlgebra.IsPerfect K A ↔ HasPropMLI K A (Module.finrank K A) := by
  constructor
  · intro hperf
    obtain ⟨s, b₀, hb₀⟩ := hev
    have hfin_s : Finite s := Module.Finite.finite_basis b₀
    have := Fintype.ofFinite s
    let e : Fin (Module.finrank K A) ≃ s :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b₀])
    let b : Module.Basis (Fin (Module.finrank K A)) K A := b₀.reindex e.symm
    have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb₀ (e i) (e j) (e.injective.ne hij)
    refine ⟨‹FiniteDimensional K A›, ⟨b, id, hb, Function.injective_id,
      EvolutionAlgebra.linearIndependent_mul_self_of_isPerfect b hb hperf⟩, ?_⟩
    intro k _ f _ hfinj _
    simpa using Fintype.card_le_of_injective f hfinj
  · rintro ⟨_, ⟨b, f, hb, hfinj, hli⟩, _⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    have hli_all : LinearIndependent K (fun i : Fin (Module.finrank K A) ↦ b i * b i) := by
      have hcomp := hli.comp (Equiv.ofBijective f hbij).symm (Equiv.bijective _).injective
      convert hcomp using 1
      ext i
      have hfix : f ((Equiv.ofBijective f hbij).symm i) = i :=
        (Equiv.ofBijective f hbij).apply_symm_apply i
      simp [hfix]
    have hspan : Submodule.span K (Set.range fun i : Fin (Module.finrank K A) ↦ b i * b i) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli_all, Fintype.card_fin])
    rw [NonAssocAlgebra.isPerfect_iff, EvolutionAlgebra.squareSubmodule_eq_span_mul_self b hb]
    exact hspan

/-- Repaired Corollary L1172 (first part): under property `2`LI, `A` admits a natural idempotent
if and only if every natural basis `b` contains an element `b i` with `b i * b i = k • b i` for
some `k ≠ 0` (so `k⁻¹ • b i` is a natural idempotent). -/
theorem cor1172_idempotent_scalar_repaired [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) (h2 : HasPropTwoLI K A) :
    (∃ e : A, IsNaturalIdempotent K e) ↔
      ∀ (b : Module.Basis (Fin (Module.finrank K A)) K A),
        EvolutionAlgebra.IsNaturalBasis b →
        ∃ (i : Fin (Module.finrank K A)) (k : K), k ≠ 0 ∧ b i * b i = k • b i := by
  have huniq := hasUniqueNaturalBasis_of_hasPropTwoLI hev h2
  constructor
  · rintro ⟨e, he⟩ b hb
    rw [isNaturalIdempotent_iff, isNaturalElement_iff] at he
    rcases he with ⟨he_idem, s, c, hc, i₀, hi₀⟩
    have hfin_s : Finite s := Module.Finite.finite_basis c
    have := Fintype.ofFinite s
    let eqv : Fin (Module.finrank K A) ≃ s :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis c])
    let c₀ : Module.Basis (Fin (Module.finrank K A)) K A := c.reindex eqv.symm
    have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
      simp only [c₀, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hc (eqv p) (eqv q) (eqv.injective.ne hpq)
    obtain ⟨σ, t, hmon⟩ := huniq.2.2 b c₀ hb hc₀
    let p₀ : Fin (Module.finrank K A) := eqv.symm i₀
    have hc₀_p : c₀ p₀ = e := by simp [c₀, p₀, hi₀]
    have hrel : e = (t p₀ : K) • b (σ p₀) := by rw [← hc₀_p, hmon p₀]
    refine ⟨σ p₀, (t p₀ : K)⁻¹, inv_ne_zero (t p₀).ne_zero, ?_⟩
    have hsq : ((t p₀ : K) • b (σ p₀)) * ((t p₀ : K) • b (σ p₀)) =
        (t p₀ : K) • b (σ p₀) := by rw [← hrel, he_idem]
    rw [smul_mul_smul_comm] at hsq
    have hcancel := congrArg (fun z : A ↦ ((t p₀ : K)⁻¹ * (t p₀ : K)⁻¹) • z) hsq
    rw [smul_smul, smul_smul] at hcancel
    have hl : ((t p₀ : K)⁻¹ * (t p₀ : K)⁻¹ * ((t p₀ : K) * (t p₀ : K))) = 1 := by
      field_simp [(t p₀).ne_zero]
    have hr : ((t p₀ : K)⁻¹ * (t p₀ : K)⁻¹ * (t p₀ : K)) = (t p₀ : K)⁻¹ := by
      field_simp [(t p₀).ne_zero]
    rw [hl, one_smul, hr] at hcancel
    exact hcancel
  · intro hall
    obtain ⟨s, b₀, hb₀⟩ := hev
    have hfin_s : Finite s := Module.Finite.finite_basis b₀
    have := Fintype.ofFinite s
    let eqv : Fin (Module.finrank K A) ≃ s :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b₀])
    let b : Module.Basis (Fin (Module.finrank K A)) K A := b₀.reindex eqv.symm
    have hb : EvolutionAlgebra.IsNaturalBasis b := fun p q hpq ↦ by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb₀ (eqv p) (eqv q) (eqv.injective.ne hpq)
    obtain ⟨i, k, hk0, hsq⟩ := hall b hb
    let b' := b.unitsSMul (fun j ↦ if j = i then Units.mk0 k⁻¹ (inv_ne_zero hk0) else 1)
    have hb'_nat : EvolutionAlgebra.IsNaturalBasis b' := fun p q hpq ↦ by
      simp only [b', Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
    have hb'i : b' i = k⁻¹ • b i := by simp [b', Module.Basis.unitsSMul_apply]
    refine ⟨k⁻¹ • b i, (isNaturalIdempotent_iff _ _).mpr
      ⟨?_, hb'i ▸ isNaturalElement_of_basis b' hb'_nat i⟩⟩
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ hk0, mul_one]

/-- Discrepancy witness for Corollary 96: on `A = OfMatrix !![2, 0; 0, 3]` over `ℚ`, `A` has
property `2`LI and a natural idempotent `(1/2) • stdBasis 0`, yet `stdBasis` has no element
satisfying `e * e = e`. -/
theorem cor1172_literal_idempotent_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 3]
    let A := EvolutionAlgebra.OfMatrix M
    HasPropTwoLI ℚ A ∧ (∃ e : A, IsNaturalIdempotent ℚ e) ∧
      ∀ i : Fin 2, EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i ≠
        EvolutionAlgebra.stdBasis M i := by
  intro M A
  have : FiniteDimensional ℚ A := Module.Finite.of_basis (EvolutionAlgebra.stdBasis M)
  have h2 : HasPropTwoLI ℚ A :=
    hasPropTwoLI_of_exists_naturalBasis_twoLI (EvolutionAlgebra.stdBasis M)
      (EvolutionAlgebra.isNaturalBasis_stdBasis M) fun i j hij ↦ by
        rw [linearIndependent_pair_iff]
        intro a b hab
        have h0 : a * (EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i) 0 +
            b * (EvolutionAlgebra.stdBasis M j * EvolutionAlgebra.stdBasis M j) 0 = 0 :=
          congrFun hab 0
        have h1 : a * (EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i) 1 +
            b * (EvolutionAlgebra.stdBasis M j * EvolutionAlgebra.stdBasis M j) 1 = 0 :=
          congrFun hab 1
        rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self] at h0 h1
        fin_cases i <;> fin_cases j <;> simp_all [M]
  have hex : ∃ e : A, IsNaturalIdempotent ℚ e := by
    let b' := (EvolutionAlgebra.stdBasis M).unitsSMul
      (fun j : Fin 2 ↦ if j = 0 then Units.mk0 (2⁻¹ : ℚ) (by norm_num) else 1)
    have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun p q hpq ↦ by
      simp only [b', Module.Basis.unitsSMul_apply, smul_mul_smul_comm,
        EvolutionAlgebra.isNaturalBasis_stdBasis M p q hpq, smul_zero]
    have hb'0 : b' 0 = (2⁻¹ : ℚ) • EvolutionAlgebra.stdBasis M 0 := by
      simp [b', Module.Basis.unitsSMul_apply]
    refine ⟨(2⁻¹ : ℚ) • EvolutionAlgebra.stdBasis M 0,
      (isNaturalIdempotent_iff _ _).mpr ⟨?_, hb'0 ▸ isNaturalElement_of_basis b' hb' 0⟩⟩
    rw [smul_mul_smul_comm]
    funext j
    change (2⁻¹ * 2⁻¹ : ℚ) * (EvolutionAlgebra.stdBasis M 0 * EvolutionAlgebra.stdBasis M 0) j =
      (2⁻¹ : ℚ) * EvolutionAlgebra.stdBasis M 0 j
    rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases j <;> simp [M, EvolutionAlgebra.stdBasis_apply]
  refine ⟨h2, hex, fun i hsq ↦ ?_⟩
  fin_cases i
  · have h0 : (EvolutionAlgebra.stdBasis M 0 * EvolutionAlgebra.stdBasis M 0) 0 =
        EvolutionAlgebra.stdBasis M 0 0 := congrFun hsq 0
    rw [EvolutionAlgebra.stdBasis_mul_self] at h0
    simp [M, EvolutionAlgebra.stdBasis_apply] at h0
  · have h1 : (EvolutionAlgebra.stdBasis M 1 * EvolutionAlgebra.stdBasis M 1) 1 =
        EvolutionAlgebra.stdBasis M 1 1 := congrFun hsq 1
    rw [EvolutionAlgebra.stdBasis_mul_self] at h1
    simp [M, EvolutionAlgebra.stdBasis_apply] at h1

end MLITheorems
end PerfectAndMLI

end Papers.arxiv_2505_01444
