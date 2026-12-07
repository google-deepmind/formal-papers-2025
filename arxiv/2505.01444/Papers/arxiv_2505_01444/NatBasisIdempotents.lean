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

public import Papers.arxiv_2505_01444.LeftRamification
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Natural-Basis Counting Invariants, Proposition 102, and Corollary 103

This module formalizes the first half of Section 4.3 (`main.tex` lines 1206–1220) of Alejandro
González Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`) under
standard Lean axioms: `(n,m)`-natural, `(n,m)`-conatural, `n`-innatural, `n`-surnatural, and
`(n,m)`-binatural evolution algebras via basis equivalence classes `NatBasisLines` (modulo
permutations and nonzero scalar rescaling), Proposition 102, and the counterexample and sharp
repaired characterizations for Corollary 103.

## Main declarations

- **Naturality counting invariants (`main.tex` L1206–1220)**: `NatBasisLines`,
  `IsNMNaturalForIdemp`, `IsNMConaturalForIdemp`, `IsNInnaturalForIdemp`,
  `IsNSurnaturalForIdemp`, `IsNMBinaturalForIdemp`,
  `hasUniqueNaturalBasis_iff_nonempty_and_subsingleton_natBasisLines`,
  `hasUniqueNaturalBasis_iff_subsingleton_natBasisLines`, `prop1212_binatural_iff`,
  `prop1212_uniqueNaturalBasis_iff`, `prop1212_rat_diag_witness`,
  `prop1212_uniqueNaturalBasis_erratum_witness`,
  `isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent`,
  `cor103_diagMatrix_fin2_zmod2_counterexample`, `cor103_repaired_of_diag_orbit`,
  `cor103_repaired_of_ramifiesSelf_of_diag`, `cor103_repaired_of_diag`,
  `cor103_repaired_of_cor1192`, `cor103_diagMatrix_fin1_rat_witness`,
  `cor103_diagMatrix_fin2_rat_witness`.

## Source correspondence

- `main.tex`, Section 4.3 (lines 1206–1220):
  - Definition 101 L1206, Proposition 102 L1212, and Corollary 103 L1218.

## Formalization notes

- **Proposition 102 (`main.tex` line 1213)**: in addition to the slip "`1,n`-natural" for
  "`1,n`-conatural", `(n,1)`-naturality requires the unique natural basis class to have *exactly*
  `n` nonzero idempotents, whereas `(1,n)`-conaturality only asserts the existence of `n` nonzero
  idempotents (`≥ n`). On `A = OfMatrix (diagMatrix (Fin 2) (ZMod 2))`,
  `HasUniqueNaturalBasis (ZMod 2) A` holds and `A` is `(1,1)`-conatural, yet `A` is not
  `(1,1)`-natural because its unique natural basis has `2` nonzero idempotents
  (`prop1212_uniqueNaturalBasis_erratum_witness`). Requiring exactness (`IsNMConaturalForIdemp K
  A 1 n ∧ ¬ IsNMConaturalForIdemp K A 1 (n + 1)`) restores equivalence
  (`prop1212_uniqueNaturalBasis_iff`), positively witnessed on `OfMatrix !![2, 0; 0, 3]` over `ℚ`
  (`prop1212_rat_diag_witness`).
- **Corollary 103 (`main.tex` line 1218)**: on `A = OfMatrix (diagMatrix (Fin 2) (ZMod 2))`,
  every natural basis equals `{e₀, e₁}` and ramifies inside itself towards `{e₀, e₁}` in one
  iteration, and `A` is `2`-surnatural (`IsNSurnaturalForIdemp (ZMod 2) A 2`), yet `A` is not
  `1`-innatural (and hence not `(2,1)`-binatural) because the nonzero idempotent `e₀ + e₁` lies in
  `0` natural-basis classes (`cor103_diagMatrix_fin2_zmod2_counterexample`). Under diagonal-square
  and ramification repairs (`cor103_repaired_of_diag_orbit`,
  `cor103_repaired_of_ramifiesSelf_of_diag`, `cor103_repaired_of_diag`,
  `cor103_repaired_of_cor1192`), `n`-surnaturality (`n = finrank K A`) holds unconditionally for
  every `K`, while `1`-innaturality and `(n, 1)`-binaturality hold iff `n ≤ 1`
  (`cor103_diagMatrix_fin1_rat_witness`, `cor103_diagMatrix_fin2_rat_witness`).
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. `(n,m)`-naturality, conaturality, innaturality, surnaturality, and binaturality -/

section NMNaturalForIdempotents

section NMDefs

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Equivalence classes of natural bases up to permutation and nonzero scalar rescaling
(`main.tex` line 1132), modeled as the set of 1-dimensional basis lines `K ∙ b i` spanned by a
natural basis `b`. -/
@[expose] def NatBasisLines : Type _ :=
  {L : Set (Submodule K A) // ∃ (s : Set A) (b : Module.Basis s K A),
    EvolutionAlgebra.IsNaturalBasis b ∧ Set.range (fun i : s ↦ Submodule.span K {b i}) = L}

/-- Definition L1207 (part 1): `A` is `(n,m)`-natural for idempotents if there exist `m` distinct
natural-basis classes each containing `n` non-zero idempotents (up to nonzero scalar rescaling). -/
def IsNMNaturalForIdemp (n m : ℕ) : Prop :=
  ∃ S : Finset (NatBasisLines K A), S.card = m ∧
    ∀ L ∈ S,
      ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L.1}).Finite ∧
      ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L.1}).ncard = n

theorem isNMNaturalForIdemp_def (n m : ℕ) :
    IsNMNaturalForIdemp K A n m =
      (∃ S : Finset (NatBasisLines K A), S.card = m ∧
        ∀ L ∈ S,
          ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧
            Submodule.span K {e} ∈ L.1}).Finite ∧
          ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧
            Submodule.span K {e} ∈ L.1}).ncard = n) := by rfl

@[grind =] theorem isNMNaturalForIdemp_iff (n m : ℕ) :
    IsNMNaturalForIdemp K A n m ↔
      ∃ S : Finset (NatBasisLines K A), S.card = m ∧
        ∀ L ∈ S,
          ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧
            Submodule.span K {e} ∈ L.1}).Finite ∧
          ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧
            Submodule.span K {e} ∈ L.1}).ncard = n := Iff.rfl

/-- Definition L1207 (part 2): `A` is `(n,m)`-conatural for idempotents if there exist `m`
distinct non-zero idempotents each appearing (up to scaling) in `n` natural-basis classes. -/
def IsNMConaturalForIdemp (n m : ℕ) : Prop :=
  ∃ E : Finset A, E.card = m ∧
    ∀ e ∈ E, NonAssocAlgebra.IsNonzeroIdempotent e ∧
      ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Finite ∧
      ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).ncard = n

theorem isNMConaturalForIdemp_def (n m : ℕ) :
    IsNMConaturalForIdemp K A n m =
      (∃ E : Finset A, E.card = m ∧
        ∀ e ∈ E, NonAssocAlgebra.IsNonzeroIdempotent e ∧
          ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Finite ∧
          ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).ncard = n) := by rfl

@[grind =] theorem isNMConaturalForIdemp_iff (n m : ℕ) :
    IsNMConaturalForIdemp K A n m ↔
      ∃ E : Finset A, E.card = m ∧
        ∀ e ∈ E, NonAssocAlgebra.IsNonzeroIdempotent e ∧
          ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Finite ∧
          ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).ncard = n := Iff.rfl

/-- Definition L1207 (part 3): `A` is `n`-innatural for idempotents if every non-zero idempotent
of `A` belongs (up to scaling) to `n`, and just `n`, natural-basis classes. -/
def IsNInnaturalForIdemp (n : ℕ) : Prop :=
  ∀ e : A, NonAssocAlgebra.IsNonzeroIdempotent e →
    ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Finite ∧
    ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).ncard = n

theorem isNInnaturalForIdemp_def (n : ℕ) :
    IsNInnaturalForIdemp K A n =
      (∀ e : A, NonAssocAlgebra.IsNonzeroIdempotent e →
        ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Finite ∧
        ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).ncard = n) := by rfl

@[grind =] theorem isNInnaturalForIdemp_iff (n : ℕ) :
    IsNInnaturalForIdemp K A n ↔
      ∀ e : A, NonAssocAlgebra.IsNonzeroIdempotent e →
        ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Finite ∧
        ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).ncard = n := Iff.rfl

/-- Definition L1207 (part 4): `A` is `n`-surnatural for idempotents if every natural-basis class
of `A` contains `n`, and just `n`, non-zero idempotents (up to scaling). -/
def IsNSurnaturalForIdemp (n : ℕ) : Prop :=
  ∀ L : NatBasisLines K A,
    ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L.1}).Finite ∧
    ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L.1}).ncard = n

theorem isNSurnaturalForIdemp_def (n : ℕ) :
    IsNSurnaturalForIdemp K A n =
      (∀ L : NatBasisLines K A,
        ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L.1}).Finite ∧
        ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧
          Submodule.span K {e} ∈ L.1}).ncard = n) := by rfl

@[grind =] theorem isNSurnaturalForIdemp_iff (n : ℕ) :
    IsNSurnaturalForIdemp K A n ↔
      ∀ L : NatBasisLines K A,
        ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L.1}).Finite ∧
        ({e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧
          Submodule.span K {e} ∈ L.1}).ncard = n := Iff.rfl

/-- Definition L1207 (part 5): `A` is `(n,m)`-binatural for idempotents if every natural-basis
class contains `n` non-zero idempotents and every non-zero idempotent belongs to `m` natural-basis
classes. -/
def IsNMBinaturalForIdemp (n m : ℕ) : Prop :=
  IsNSurnaturalForIdemp K A n ∧ IsNInnaturalForIdemp K A m

theorem isNMBinaturalForIdemp_def (n m : ℕ) :
    IsNMBinaturalForIdemp K A n m =
      (IsNSurnaturalForIdemp K A n ∧ IsNInnaturalForIdemp K A m) := by rfl

@[grind =] theorem isNMBinaturalForIdemp_iff (n m : ℕ) :
    IsNMBinaturalForIdemp K A n m ↔
      IsNSurnaturalForIdemp K A n ∧ IsNInnaturalForIdemp K A m := Iff.rfl

end NMDefs

section NMResults

private noncomputable def natBasisLinesOfBasis {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    NatBasisLines K A :=
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  let b' : Module.Basis (Set.range b) K A := b.reindex e
  have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun u v huv ↦ by
    simp only [b', Module.Basis.reindex_apply]
    exact hb _ _ (e.symm.injective.ne huv)
  ⟨Set.range (fun i : Set.range b ↦ Submodule.span K {b' i}), Set.range b, b', hb', rfl⟩

private lemma mem_natBasisLinesOfBasis_iff {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (ℓ : Submodule K A) :
    ℓ ∈ (natBasisLinesOfBasis b hb).1 ↔ ∃ i : ι, Submodule.span K {b i} = ℓ := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(Equiv.ofInjective b b.injective).symm u, by
      simp [Module.Basis.reindex_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Equiv.ofInjective b b.injective i, by
      simp [Module.Basis.reindex_apply]⟩

private lemma span_singleton_eq_span_singleton_of_isNonzeroIdempotent {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {e₁ e₂ : A} (h₁ : NonAssocAlgebra.IsNonzeroIdempotent e₁)
    (h₂ : NonAssocAlgebra.IsNonzeroIdempotent e₂)
    (hspan : Submodule.span K {e₁} = Submodule.span K {e₂}) : e₁ = e₂ := by
  have he₁_mem : e₁ ∈ Submodule.span K {e₂} := hspan ▸ Submodule.subset_span (Set.mem_singleton e₁)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp he₁_mem
  have hk0 : k ≠ 0 := fun h0 ↦ h₁.1 (by rw [← hk, h0, zero_smul])
  have hsq : e₁ * e₁ = (k * k) • e₂ := by
    rw [← hk, smul_mul_smul_comm, h₂.2]
  rw [h₁.2, ← hk] at hsq
  have hdiff : (k * k - k) • e₂ = 0 := by rw [sub_smul, hsq, sub_self]
  have hkk : k * k = k := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right h₂.1)
  have hk1 : k = 1 := mul_left_cancel₀ hk0 (by simpa [mul_one] using hkk)
  rw [← hk, hk1, one_smul]

/-- In a finite-dimensional algebra `A` over `K`, `A` has a unique natural basis iff
`NatBasisLines K A` is both nonempty and a subsingleton (i.e., `NatBasisLines K A`
contains a unique equivalence class of natural bases up to permutation and nonzero scaling). -/
theorem hasUniqueNaturalBasis_iff_nonempty_and_subsingleton_natBasisLines
    (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A] :
    HasUniqueNaturalBasis K A ↔
      Nonempty (NatBasisLines K A) ∧ Subsingleton (NatBasisLines K A) := by
  classical
  constructor
  · intro huniq
    obtain ⟨s₀, b₀, hb₀⟩ := huniq.2.1
    refine ⟨⟨natBasisLinesOfBasis b₀ hb₀⟩, ⟨fun L₁ L₂ ↦ Subtype.ext ?_⟩⟩
    obtain ⟨s₁, b₁, hb₁, hrange₁⟩ := L₁.2
    obtain ⟨s₂, b₂, hb₂, hrange₂⟩ := L₂.2
    have hfin₁ : Finite s₁ := Module.Finite.finite_basis b₁
    have hfin₂ : Finite s₂ := Module.Finite.finite_basis b₂
    have := Fintype.ofFinite s₁
    have := Fintype.ofFinite s₂
    let e₁ : s₁ ≃ Fin (Module.finrank K A) :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b₁])
    let e₂ : s₂ ≃ Fin (Module.finrank K A) :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b₂])
    let b₁' : Module.Basis (Fin (Module.finrank K A)) K A := b₁.reindex e₁
    let b₂' : Module.Basis (Fin (Module.finrank K A)) K A := b₂.reindex e₂
    have hb₁' : EvolutionAlgebra.IsNaturalBasis b₁' := fun p q hpq ↦ by
      simp only [b₁', Module.Basis.reindex_apply]
      exact hb₁ _ _ (e₁.symm.injective.ne hpq)
    have hb₂' : EvolutionAlgebra.IsNaturalBasis b₂' := fun p q hpq ↦ by
      simp only [b₂', Module.Basis.reindex_apply]
      exact hb₂ _ _ (e₂.symm.injective.ne hpq)
    obtain ⟨σ, t, hmon⟩ := huniq.2.2 b₁' b₂' hb₁' hb₂'
    rw [← hrange₁, ← hrange₂]
    ext ℓ; constructor
    · rintro ⟨u, rfl⟩
      let k := σ.symm (e₁ u)
      have hk := hmon k
      simp only [b₁', b₂', k, Module.Basis.reindex_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply] at hk
      refine ⟨e₂.symm k, ?_⟩
      dsimp only
      rw [hk, Submodule.span_singleton_smul_eq (t k).isUnit]
    · rintro ⟨v, rfl⟩
      have hv := hmon (e₂ v)
      simp only [b₁', b₂', Module.Basis.reindex_apply, Equiv.symm_apply_apply] at hv
      refine ⟨e₁.symm (σ (e₂ v)), ?_⟩
      dsimp only
      rw [hv, Submodule.span_singleton_smul_eq (t (e₂ v)).isUnit]
  · rintro ⟨⟨L₀⟩, hsub⟩
    obtain ⟨s₀, b₀, hb₀, _⟩ := L₀.2
    refine ⟨‹_›, ⟨s₀, b₀, hb₀⟩, fun b c hb hc ↦ ?_⟩
    have hEq : natBasisLinesOfBasis b hb = natBasisLinesOfBasis c hc := hsub.elim _ _
    have hlines : (natBasisLinesOfBasis b hb).1 = (natBasisLinesOfBasis c hc).1 :=
      congrArg Subtype.val hEq
    have hex : ∀ i : Fin (Module.finrank K A),
        ∃ (j : Fin (Module.finrank K A)) (u : Kˣ), c i = (u : K) • b j := by
      intro i
      have hmem : Submodule.span K {c i} ∈ (natBasisLinesOfBasis b hb).1 := by
        rw [hlines, mem_natBasisLinesOfBasis_iff]
        exact ⟨i, rfl⟩
      rw [mem_natBasisLinesOfBasis_iff] at hmem
      obtain ⟨j, hj⟩ := hmem
      have hci_mem : c i ∈ Submodule.span K {b j} :=
        hj ▸ Submodule.subset_span (Set.mem_singleton _)
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hci_mem
      have hk0 : k ≠ 0 := fun h0 ↦ c.ne_zero i (by rw [← hk, h0, zero_smul])
      exact ⟨j, Units.mk0 k hk0, hk.symm⟩
    choose f t hft using hex
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfeq
      by_contra hne
      have hdep : (t i₂ : K) • c i₁ + (-(t i₁ : K)) • c i₂ = 0 := by
        rw [hft i₁, hft i₂, hfeq, smul_smul, smul_smul, ← add_smul, mul_comm (t i₂ : K),
          neg_mul, add_neg_cancel, zero_smul]
      have hsum : ∑ p : Fin (Module.finrank K A),
          (if p = i₁ then (t i₂ : K) else if p = i₂ then -(t i₁ : K) else 0) • c p = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        have hi₂_er : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi₂_er]
        have hrest : ∑ p ∈ (Finset.univ.erase i₁).erase i₂,
            (if p = i₁ then (t i₂ : K) else if p = i₂ then -(t i₁ : K) else 0) • c p = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp2 : p ≠ i₂ := (Finset.mem_erase.mp hp).1
          have hp1 : p ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
          simp [hp1, hp2]
        rw [hrest, add_zero]
        simp only [Ne.symm hne, ↓reduceIte]
        exact hdep
      have hzero := Fintype.linearIndependent_iff.mp c.linearIndependent _ hsum i₁
      simp only [↓reduceIte] at hzero
      exact (t i₂).ne_zero hzero
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), t, hft⟩

theorem HasUniqueNaturalBasis.subsingleton_natBasisLines {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] (huniq : HasUniqueNaturalBasis K A) :
    Subsingleton (NatBasisLines K A) :=
  have := huniq.1
  ((hasUniqueNaturalBasis_iff_nonempty_and_subsingleton_natBasisLines K A).mp huniq).2

/-- In a finite-dimensional evolution algebra `A` over `K`, `HasUniqueNaturalBasis K A` is
equivalent to `Subsingleton (NatBasisLines K A)`. -/
theorem hasUniqueNaturalBasis_iff_subsingleton_natBasisLines (K A : Type*) [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    HasUniqueNaturalBasis K A ↔ Subsingleton (NatBasisLines K A) := by
  obtain ⟨s, b, hb⟩ := hev
  rw [hasUniqueNaturalBasis_iff_nonempty_and_subsingleton_natBasisLines]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨natBasisLinesOfBasis b hb⟩, h⟩⟩

/-- Proposition L1212 (part 1): `A` is `(n,m)`-binatural for idempotents if and only if `A` is
`m`-innatural and `n`-surnatural. -/
theorem prop1212_binatural_iff (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (n m : ℕ) :
    IsNMBinaturalForIdemp K A n m ↔ IsNInnaturalForIdemp K A m ∧ IsNSurnaturalForIdemp K A n :=
  and_comm

/-- Proposition L1212 (part 2, repaired with exactness and `"1,n-conatural"`): when `A` has a
unique natural basis (`HasUniqueNaturalBasis K A`), `A` is `(n,1)`-natural for idempotents if and
only if `A` is `(1,n)`-conatural for idempotents and `¬ IsNMConaturalForIdemp K A 1 (n + 1)`. -/
theorem prop1212_uniqueNaturalBasis_iff (K A : Type*) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (huniq : HasUniqueNaturalBasis K A) (n : ℕ) :
    IsNMNaturalForIdemp K A n 1 ↔
      (IsNMConaturalForIdemp K A 1 n ∧ ¬ IsNMConaturalForIdemp K A 1 (n + 1)) := by
  classical
  have := huniq.1
  obtain ⟨⟨L₀⟩, hsub⟩ :=
    (hasUniqueNaturalBasis_iff_nonempty_and_subsingleton_natBasisLines K A).mp huniq
  obtain ⟨s, b, _, hrange⟩ := L₀.2
  have hs_fin : Finite s := Module.Finite.finite_basis b
  have hL₀_fin : L₀.1.Finite := hrange ▸ Set.finite_range _
  let I₀ : Set A := {e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span K {e} ∈ L₀.1}
  have hL₀_sub_fin : Finite L₀.1 := hL₀_fin.to_subtype
  have hI₀_sub_fin : Finite I₀ :=
    Finite.of_injective (fun e : I₀ ↦ (⟨Submodule.span K {(e : A)}, e.2.2⟩ : L₀.1))
      (fun x y hxy ↦ Subtype.ext
        (span_singleton_eq_span_singleton_of_isNonzeroIdempotent x.2.1 y.2.1
          (congrArg Subtype.val hxy)))
  have hI₀_fin : I₀.Finite := Set.toFinite I₀
  constructor
  · rintro ⟨S, hScard, hS⟩
    obtain ⟨L₁, hSeq⟩ := Finset.card_eq_one.mp hScard
    have hL₁_eq : L₁ = L₀ := hsub.elim L₁ L₀
    have hncard : I₀.ncard = n := by
      dsimp only [I₀]
      rw [← hL₁_eq]
      exact (hS L₁ (hSeq ▸ Finset.mem_singleton_self L₁)).2
    refine ⟨⟨hI₀_fin.toFinset, ?_, ?_⟩, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card _ hI₀_fin, hncard]
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      have hset_eq : {L : NatBasisLines K A | Submodule.span K {e} ∈ L.1} = {L₀} := by
        ext L; exact ⟨fun _ ↦ hsub.elim L L₀, fun h ↦ h ▸ he.2⟩
      refine ⟨he.1, ?_, ?_⟩
      · rw [hset_eq]; exact Set.finite_singleton L₀
      · rw [hset_eq, Set.ncard_singleton]
    · rintro ⟨E, hEcard, hE⟩
      have hE_sub : (E : Set A) ⊆ I₀ := by
        intro e heE
        obtain ⟨hidem, _, hncard1⟩ := hE e (Finset.mem_coe.mp heE)
        have hne_L : ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Set.ncard_empty] at hncard1
          omega
        obtain ⟨L₁, hL₁⟩ := hne_L
        exact ⟨hidem, hsub.elim L₁ L₀ ▸ hL₁⟩
      have hle := Set.ncard_le_ncard hE_sub hI₀_fin
      rw [Set.ncard_coe_finset, hEcard, hncard] at hle
      omega
  · rintro ⟨⟨E, hEcard, hE⟩, hnot_succ⟩
    refine ⟨{L₀}, Finset.card_singleton L₀, fun L hL ↦ ?_⟩
    rw [Finset.mem_singleton.mp hL]
    have hE_sub : (E : Set A) ⊆ I₀ := by
      intro e heE
      obtain ⟨hidem, _, hncard1⟩ := hE e (Finset.mem_coe.mp heE)
      have hne_L : ({L : NatBasisLines K A | Submodule.span K {e} ∈ L.1}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at hncard1
        omega
      obtain ⟨L₁, hL₁⟩ := hne_L
      exact ⟨hidem, hsub.elim L₁ L₀ ▸ hL₁⟩
    have hle := Set.ncard_le_ncard hE_sub hI₀_fin
    rw [Set.ncard_coe_finset, hEcard] at hle
    change I₀.Finite ∧ I₀.ncard = n
    refine ⟨hI₀_fin, le_antisymm ?_ hle⟩
    by_contra hgt
    have hsub_ne : ¬ I₀ ⊆ (E : Set A) := by
      intro hsub'
      have hle' := Set.ncard_le_ncard hsub' (Finset.finite_toSet E)
      rw [Set.ncard_coe_finset, hEcard] at hle'
      omega
    obtain ⟨e₀, he₀, he₀_not_E⟩ := Set.not_subset.mp hsub_ne
    apply hnot_succ
    refine ⟨insert e₀ E, Finset.card_insert_of_notMem he₀_not_E ▸ by omega, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · have hset_eq : {L : NatBasisLines K A | Submodule.span K {x} ∈ L.1} = {L₀} := by
        ext L; exact ⟨fun _ ↦ hsub.elim L L₀, fun h ↦ h ▸ he₀.2⟩
      refine ⟨he₀.1, ?_, ?_⟩
      · rw [hset_eq]; exact Set.finite_singleton L₀
      · rw [hset_eq, Set.ncard_singleton]
    · exact hE x hxE

/-- Positive verification of Proposition L1212 on `A = OfMatrix !![2, 0; 0, 3]` over `ℚ`:
up to permutation and nonzero scalar rescaling (`NatBasisLines`), `A` has a unique natural basis
class, is `(2,1)`-natural for idempotents, is `(1,2)`-conatural for idempotents, and is not
`(1,3)`-conatural for idempotents. -/
theorem prop1212_rat_diag_witness :
    let A := EvolutionAlgebra.OfMatrix !![(2 : ℚ), 0; 0, 3]
    HasUniqueNaturalBasis ℚ A ∧ IsNMNaturalForIdemp ℚ A 2 1 ∧
      IsNMConaturalForIdemp ℚ A 1 2 ∧ ¬ IsNMConaturalForIdemp ℚ A 1 3 := by
  intro A
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![(2 : ℚ), 0; 0, 3]
  have : FiniteDimensional ℚ A := Module.Finite.of_basis (EvolutionAlgebra.stdBasis M)
  have h2 : HasPropTwoLI ℚ A := cor1172_literal_idempotent_witness.1
  have huniq : HasUniqueNaturalBasis ℚ A :=
    hasUniqueNaturalBasis_of_hasPropTwoLI (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix M) h2
  let bIdem : Module.Basis (Fin 2) ℚ A :=
    (EvolutionAlgebra.stdBasis M).unitsSMul
      (![Units.mk0 (2⁻¹ : ℚ) (by norm_num), Units.mk0 (3⁻¹ : ℚ) (by norm_num)])
  have hbIdem_nat : EvolutionAlgebra.IsNaturalBasis bIdem := fun i j hij ↦ by
    simp only [bIdem, Module.Basis.unitsSMul_apply, smul_mul_smul_comm,
      EvolutionAlgebra.isNaturalBasis_stdBasis M i j hij, smul_zero]
  have hbIdem_idem : ∀ i : Fin 2, NonAssocAlgebra.IsNonzeroIdempotent (bIdem i) := by
    intro i
    refine ⟨bIdem.ne_zero i, ?_⟩
    funext j
    simp only [A, bIdem, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, Units.smul_def,
      EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_mul_self,
      EvolutionAlgebra.stdBasis_apply]
    fin_cases i <;> fin_cases j <;> norm_num [M]
  let L₀ : NatBasisLines ℚ A := natBasisLinesOfBasis bIdem hbIdem_nat
  have hnat21 : IsNMNaturalForIdemp ℚ A 2 1 := by
    refine ⟨{L₀}, Finset.card_singleton L₀, fun L hL ↦ ?_⟩
    rw [Finset.mem_singleton.mp hL]
    have hset : {e : A | NonAssocAlgebra.IsNonzeroIdempotent e ∧ Submodule.span ℚ {e} ∈ L₀.1} =
        Set.range bIdem := by
      ext x; constructor
      · rintro ⟨hx_idem, hx_mem⟩
        rw [mem_natBasisLinesOfBasis_iff] at hx_mem
        obtain ⟨i, hi⟩ := hx_mem
        exact ⟨i, span_singleton_eq_span_singleton_of_isNonzeroIdempotent
          (hbIdem_idem i) hx_idem hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨hbIdem_idem i, (mem_natBasisLinesOfBasis_iff bIdem hbIdem_nat _).mpr ⟨i, rfl⟩⟩
    rw [hset]
    exact ⟨Set.finite_range bIdem, by
      rw [Set.ncard_range_of_injective bIdem.injective, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
  obtain ⟨hconat, hnot3⟩ := (prop1212_uniqueNaturalBasis_iff ℚ A huniq 2).mp hnat21
  exact ⟨huniq, hnat21, hconat, hnot3⟩

/-- Discrepancy witness for Proposition 102 (`main.tex` line 1213): on
`A = OfMatrix (diagMatrix (Fin 2) (ZMod 2))`, `HasUniqueNaturalBasis (ZMod 2) A` holds and `A` is
`(1,1)`-conatural for idempotents (both `e₀` and `e₁` appear in `1` natural basis), yet `A` is
not `(1,1)`-natural because its unique natural basis has `2` nonzero idempotents. -/
theorem prop1212_uniqueNaturalBasis_erratum_witness :
    let A := EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin 2) (ZMod 2))
    HasUniqueNaturalBasis (ZMod 2) A ∧
      IsNMConaturalForIdemp (ZMod 2) A 1 1 ∧ ¬ IsNMNaturalForIdemp (ZMod 2) A 1 1 := by
  intro A
  classical
  let M := EvolutionAlgebra.diagMatrix (Fin 2) (ZMod 2)
  have huniq : HasUniqueNaturalBasis (ZMod 2) A := diagMatrix_hasUniqueNaturalBasis 2 (ZMod 2)
  have := huniq.subsingleton_natBasisLines
  let L₀ : NatBasisLines (ZMod 2) A :=
    natBasisLinesOfBasis (EvolutionAlgebra.stdBasis M) (EvolutionAlgebra.isNaturalBasis_stdBasis M)
  have hidem : ∀ i : Fin 2,
      NonAssocAlgebra.IsNonzeroIdempotent (EvolutionAlgebra.stdBasis M i) := by
    intro i
    refine ⟨(EvolutionAlgebra.stdBasis M).ne_zero i, ?_⟩
    funext j
    rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_apply]
    fin_cases i <;> fin_cases j <;> simp [M, EvolutionAlgebra.diagMatrix_apply]
  have hconat : ∀ (E : Finset A),
      (∀ e ∈ E, ∃ i : Fin 2, e = EvolutionAlgebra.stdBasis M i) →
      IsNMConaturalForIdemp (ZMod 2) A 1 E.card := by
    intro E hE
    refine ⟨E, rfl, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hE e he
    have hset : {L : NatBasisLines (ZMod 2) A |
        Submodule.span (ZMod 2) {EvolutionAlgebra.stdBasis M i} ∈ L.1} = {L₀} := by
      ext L
      exact ⟨fun _ ↦ Subsingleton.elim L L₀, fun h ↦ h ▸
        (mem_natBasisLinesOfBasis_iff (EvolutionAlgebra.stdBasis M)
          (EvolutionAlgebra.isNaturalBasis_stdBasis M) _).mpr ⟨i, rfl⟩⟩
    refine ⟨hidem i, ?_, ?_⟩
    · rw [hset]; exact Set.finite_singleton L₀
    · rw [hset, Set.ncard_singleton]
  let e₀ : A := EvolutionAlgebra.stdBasis M 0
  let e₁ : A := EvolutionAlgebra.stdBasis M 1
  have h11 : IsNMConaturalForIdemp (ZMod 2) A 1 1 := by
    simpa using hconat ({e₀} : Finset A) (fun e he ↦ ⟨0, Finset.mem_singleton.mp he⟩)
  have h12 : IsNMConaturalForIdemp (ZMod 2) A 1 2 := by
    have hne : e₀ ≠ e₁ := (EvolutionAlgebra.stdBasis M).injective.ne (by decide)
    have hcard : ({e₀, e₁} : Finset A).card = 2 := Finset.card_pair hne
    simpa [hcard] using hconat ({e₀, e₁} : Finset A)
      (fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨0, rfl⟩
        · exact ⟨1, Finset.mem_singleton.mp he'⟩)
  have hnot11 : ¬ IsNMNaturalForIdemp (ZMod 2) A 1 1 := fun h ↦
    ((prop1212_uniqueNaturalBasis_iff (ZMod 2) A huniq 1).mp h).2 h12
  exact ⟨huniq, h11, hnot11⟩

/-- General positive and dichotomy theorem for natural-basis idempotent counting: if a
finite-dimensional algebra `A` over a field `K` admits a natural basis `e : Module.Basis ι K A`
consisting of idempotents (`∀ i, e i * e i = e i`), then:
1. `A` satisfies property `2`LI (`HasPropTwoLI K A`) and has a unique natural basis
   (`HasUniqueNaturalBasis K A`).
2. `A` is `(Module.finrank K A)`-surnatural for idempotents (`IsNSurnaturalForIdemp`).
3. If `Module.finrank K A ≤ 1`, `A` is `1`-innatural and `(Module.finrank K A, 1)`-binatural.
4. If `2 ≤ Module.finrank K A`, `A` is neither `1`-innatural nor `(Module.finrank K A, 1)`-binatural
   (since `e i₀ + e i₁` is a nonzero idempotent lying in `0` natural-basis line classes). -/
theorem isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent
    (K A : Type*) {ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (e : Module.Basis ι K A) (he_nat : EvolutionAlgebra.IsNaturalBasis e)
    (he_sq : ∀ i : ι, e i * e i = e i) :
    HasPropTwoLI K A ∧
      HasUniqueNaturalBasis K A ∧
      IsNSurnaturalForIdemp K A (Module.finrank K A) ∧
      (Module.finrank K A ≤ 1 →
        IsNInnaturalForIdemp K A 1 ∧ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) ∧
      (2 ≤ Module.finrank K A →
        ¬ IsNInnaturalForIdemp K A 1 ∧ ¬ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) := by
  classical
  have hfin_ι : Finite ι := Module.Finite.finite_basis e
  have := Fintype.ofFinite ι
  have h2 : HasPropTwoLI K A :=
    hasPropTwoLI_of_exists_naturalBasis_twoLI e he_nat fun i j hij ↦ by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, he_sq i, he_sq j] at ha
      have hi := congrArg (fun z ↦ e.repr z i) ha
      have hj := congrArg (fun z ↦ e.repr z j) ha
      simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm, Finsupp.zero_apply,
        mul_one, mul_zero, add_zero, zero_add] at hi hj
      intro k; fin_cases k <;> assumption
  have huniq : HasUniqueNaturalBasis K A :=
    hasUniqueNaturalBasis_of_hasPropTwoLI (EvolutionAlgebra.IsEvolutionAlgebra.of_basis e he_nat) h2
  have hsub : Subsingleton (NatBasisLines K A) := huniq.subsingleton_natBasisLines
  let L₀ : NatBasisLines K A := natBasisLinesOfBasis e he_nat
  have hidem : ∀ i : ι, NonAssocAlgebra.IsNonzeroIdempotent (e i) :=
    fun i ↦ ⟨e.ne_zero i, he_sq i⟩
  have hsur : IsNSurnaturalForIdemp K A (Module.finrank K A) := by
    intro L
    rw [hsub.elim L L₀]
    have hset : {x : A | NonAssocAlgebra.IsNonzeroIdempotent x ∧
        Submodule.span K {x} ∈ L₀.1} = Set.range e := by
      ext x; constructor
      · rintro ⟨hx_idem, hx_mem⟩
        rw [mem_natBasisLinesOfBasis_iff] at hx_mem
        obtain ⟨i, hi⟩ := hx_mem
        exact ⟨i, span_singleton_eq_span_singleton_of_isNonzeroIdempotent (hidem i) hx_idem hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨hidem i, (mem_natBasisLinesOfBasis_iff e he_nat _).mpr ⟨i, rfl⟩⟩
    rw [hset]
    exact ⟨Set.finite_range e, by
      rw [Set.ncard_range_of_injective e.injective, Nat.card_eq_fintype_card,
        Module.finrank_eq_card_basis e]⟩
  refine ⟨h2, huniq, hsur, ?_, ?_⟩
  · intro hle
    have hin : IsNInnaturalForIdemp K A 1 := by
      intro x hx
      rw [Module.finrank_eq_card_basis e] at hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hcard0 | hcard1
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
        exfalso; apply hx.1
        rw [← e.sum_repr x]; simp
      · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
        have hx_eq : x = (e.repr x i₀) • e i₀ := by
          conv_lhs => rw [← e.sum_repr x]
          rw [Fintype.sum_eq_single i₀ fun i hi ↦ (hi (hi₀ i)).elim]
        let c := e.repr x i₀
        have hc0 : c ≠ 0 :=
          fun h0 ↦ hx.1 (by rw [hx_eq, show e.repr x i₀ = 0 from h0, zero_smul])
        have hsq : x * x = (c * c) • e i₀ := by
          calc x * x = (c • e i₀) * (c • e i₀) := by rw [hx_eq]
            _ = (c * c) • (e i₀ * e i₀) := smul_mul_smul_comm c (e i₀) c (e i₀)
            _ = (c * c) • e i₀ := by rw [he_sq i₀]
        rw [hx.2, hx_eq] at hsq
        have hdiff : (c * c - c) • e i₀ = 0 := by rw [sub_smul, hsq, sub_self]
        have hcc : c * c = c :=
          sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (e.ne_zero i₀))
        have hc1 : c = 1 := mul_left_cancel₀ hc0 (by simpa [mul_one] using hcc)
        have hxe : x = e i₀ := by rw [hx_eq, show e.repr x i₀ = 1 from hc1, one_smul]
        have hset : {L : NatBasisLines K A | Submodule.span K {x} ∈ L.1} = {L₀} := by
          ext L
          exact ⟨fun _ ↦ hsub.elim L L₀, fun h ↦ h ▸ hxe ▸
            (mem_natBasisLinesOfBasis_iff e he_nat _).mpr ⟨i₀, rfl⟩⟩
        rw [hset]
        exact ⟨Set.finite_singleton L₀, Set.ncard_singleton L₀⟩
    exact ⟨hin, hsur, hin⟩
  · intro hge
    rw [Module.finrank_eq_card_basis e] at hge
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
    let x : A := e i₀ + e i₁
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hrep := congrArg (fun z ↦ e.repr z i₀) h0
      simp [x, map_add, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne] at hrep
    have hx_sq : x * x = x := by
      dsimp only [x]
      rw [add_mul, mul_add, mul_add, he_nat i₀ i₁ hne, he_nat i₁ i₀ hne.symm,
        he_sq i₀, he_sq i₁, add_zero, zero_add]
    have hx_idem : NonAssocAlgebra.IsNonzeroIdempotent x := ⟨hx_ne, hx_sq⟩
    have hnot_in : ¬ IsNInnaturalForIdemp K A 1 := by
      intro hin
      have hcard1 := (hin x hx_idem).2
      have hne_empty : ({L : NatBasisLines K A | Submodule.span K {x} ∈ L.1}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at hcard1
        omega
      obtain ⟨L, hL⟩ := hne_empty
      rw [Set.mem_ofPred_eq, hsub.elim L L₀, mem_natBasisLinesOfBasis_iff] at hL
      obtain ⟨k, hk⟩ := hL
      have heq := span_singleton_eq_span_singleton_of_isNonzeroIdempotent (hidem k) hx_idem hk
      have hi₀ := congrArg (fun z ↦ e.repr z i₀) heq
      have hi₁ := congrArg (fun z ↦ e.repr z i₁) heq
      simp only [x, map_add, Module.Basis.repr_self, Finsupp.single_apply] at hi₀ hi₁
      by_cases hki₀ : k = i₀
      · subst hki₀; simp [hne, Ne.symm hne] at hi₁
      · simp [hki₀, hne] at hi₀
    exact ⟨hnot_in, fun hbi ↦ hnot_in hbi.2⟩

/-- Refutation of Corollary 103 (`main.tex` line 1218): on
`A = OfMatrix (diagMatrix (Fin 2) (ZMod 2))`, every natural basis `c` has `Set.range c = B` and
ramifies inside itself towards the standard basis `B = {e₀, e₁}` in one iteration and `A` is
`2`-surnatural, yet `A` is not `1`-innatural (and hence not `(2,1)`-binatural) because `e₀ + e₁` is
a nonzero idempotent belonging to `0` natural bases. -/
theorem cor103_diagMatrix_fin2_zmod2_counterexample :
    let M := EvolutionAlgebra.diagMatrix (Fin 2) (ZMod 2)
    let A := EvolutionAlgebra.OfMatrix M
    let B : Set A := Set.range (EvolutionAlgebra.stdBasis M)
    (∀ (s : Set A) (c : Module.Basis s (ZMod 2) A), EvolutionAlgebra.IsNaturalBasis c →
      Set.range c = B ∧ RamifiesInsideSelfInOneStep (Set.range c) B) ∧
      IsNSurnaturalForIdemp (ZMod 2) A 2 ∧
      ¬ IsNInnaturalForIdemp (ZMod 2) A 1 ∧
      ¬ IsNMBinaturalForIdemp (ZMod 2) A 2 1 := by
  intro M A B
  let b := EvolutionAlgebra.stdBasis M
  have : FiniteDimensional (ZMod 2) A := Module.Finite.of_basis b
  have huniq : HasUniqueNaturalBasis (ZMod 2) A := diagMatrix_hasUniqueNaturalBasis 2 (ZMod 2)
  have hC_eq_B : ∀ (s : Set A) (c : Module.Basis s (ZMod 2) A),
      EvolutionAlgebra.IsNaturalBasis c → Set.range c = B := by
    intro s c hc
    obtain ⟨σ, u, hc_eq⟩ := monomial_equiv_of_hasUniqueNaturalBasis huniq
      b (EvolutionAlgebra.isNaturalBasis_stdBasis M) c hc
    ext x; constructor
    · rintro ⟨j, rfl⟩
      have h1 := hc_eq (σ.symm j)
      have hu1 : u (σ.symm j) = 1 := Subsingleton.elim _ _
      rw [Equiv.apply_symm_apply, hu1, Units.val_one, one_smul] at h1
      exact ⟨σ.symm j, h1.symm⟩
    · rintro ⟨i, rfl⟩
      have h1 := hc_eq i
      have hu1 : u i = 1 := Subsingleton.elim _ _
      rw [hu1, Units.val_one, one_smul] at h1
      exact ⟨σ i, h1⟩
  obtain ⟨_, hram_all, hidem⟩ := cor1202_repaired_diagMatrix_zmod2_witness
  have hfin : Module.finrank (ZMod 2) A = 2 := by simp [A, EvolutionAlgebra.finrank_ofMatrix]
  obtain ⟨_, _, hsur, _, hge2⟩ :=
    isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent (ZMod 2) A b
      (EvolutionAlgebra.isNaturalBasis_stdBasis M)
      (fun i ↦ ((isNaturalIdempotent_iff _ _).mp (hidem i)).1)
  rw [hfin] at hsur hge2
  obtain ⟨hnot_in, hnot_bi⟩ := hge2 le_rfl
  exact ⟨fun s c hc ↦ ⟨hC_eq_B s c hc, hram_all s c hc⟩, hsur, hnot_in, hnot_bi⟩

/-- General-field repaired Corollary 103 (`main.tex` line 1218) under scalar-orbit
ramification and diagonal squares: `A` is `(Module.finrank K A)`-surnatural unconditionally over
every field `K` (including `ℚ`, `ℝ`, and `ℂ`), and is `1`-innatural and `(Module.finrank K A,
1)`-binatural iff `Module.finrank K A ≤ 1`. -/
theorem cor103_repaired_of_diag_orbit (K A : Type*) {ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      ∃ t : ι → Kˣ, RamifiesInsideSelfInOneStep (Set.range c)
        (Set.range fun i : ι ↦ (t i : K) • b i)) :
    HasPropTwoLI K A ∧
      HasUniqueNaturalBasis K A ∧
      IsNSurnaturalForIdemp K A (Module.finrank K A) ∧
      (Module.finrank K A ≤ 1 →
        IsNInnaturalForIdemp K A 1 ∧ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) ∧
      (2 ≤ Module.finrank K A →
        ¬ IsNInnaturalForIdemp K A 1 ∧ ¬ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) := by
  obtain ⟨_, e, he_nat, he_idem⟩ := cor1202_repaired_of_diag_orbit b hb hdiag hram
  exact isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent K A e he_nat
    fun i ↦ ((isNaturalIdempotent_iff _ _).mp (he_idem i)).1

/-- Repaired Corollary 103 under self-ramification of `b` and diagonal squares (valid over
every field `K`, including `ℚ`, `ℝ`, and `ℂ`). -/
theorem cor103_repaired_of_ramifiesSelf_of_diag (K A : Type*) {ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : RamifiesInsideSelfInOneStep (Set.range b) (Set.range b)) :
    HasPropTwoLI K A ∧
      HasUniqueNaturalBasis K A ∧
      IsNSurnaturalForIdemp K A (Module.finrank K A) ∧
      (Module.finrank K A ≤ 1 →
        IsNInnaturalForIdemp K A 1 ∧ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) ∧
      (2 ≤ Module.finrank K A →
        ¬ IsNInnaturalForIdemp K A 1 ∧ ¬ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) :=
  isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent K A b hb
    fun i ↦ ((isNaturalIdempotent_iff _ _).mp
      (isNaturalIdempotent_of_ramifiesInsideSelfInOneStep_of_diag b hb hdiag hram i)).1

/-- Repaired Corollary 103 under the fixed-set ramification hypothesis of Corollary 100
and diagonal squares (valid for `|K| ≤ 3`). -/
theorem cor103_repaired_of_diag (K A : Type*) {ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      RamifiesInsideSelfInOneStep (Set.range c) (Set.range b)) :
    HasPropTwoLI K A ∧
      HasUniqueNaturalBasis K A ∧
      IsNSurnaturalForIdemp K A (Module.finrank K A) ∧
      (Module.finrank K A ≤ 1 →
        IsNInnaturalForIdemp K A 1 ∧ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) ∧
      (2 ≤ Module.finrank K A →
        ¬ IsNInnaturalForIdemp K A 1 ∧ ¬ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) :=
  isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent K A b hb
    fun i ↦ ((isNaturalIdempotent_iff _ _).mp (cor1202_repaired_of_diag b hb hdiag hram i)).1

/-- Repaired Corollary 103 under the hypotheses of Corollary 99 (`HasPropTwoLI K A` and
diagonal squares). -/
theorem cor103_repaired_of_cor1192 (K A : Type*) {ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (h2 : HasPropTwoLI K A) (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      ∃ (s' : Set A) (b' : Module.Basis s' K A), EvolutionAlgebra.IsNaturalBasis b' ∧
        RamifiesInsideSelfInOneStep (Set.range c) (Set.range b')) :
    HasPropTwoLI K A ∧
      HasUniqueNaturalBasis K A ∧
      IsNSurnaturalForIdemp K A (Module.finrank K A) ∧
      (Module.finrank K A ≤ 1 →
        IsNInnaturalForIdemp K A 1 ∧ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) ∧
      (2 ≤ Module.finrank K A →
        ¬ IsNInnaturalForIdemp K A 1 ∧ ¬ IsNMBinaturalForIdemp K A (Module.finrank K A) 1) := by
  obtain ⟨_, _, e, he_nat, he_idem⟩ := cor1192_repaired_of_diag h2 b hb hdiag hram
  exact isNSurnaturalForIdemp_and_innatural_dichotomy_of_basis_idempotent K A e he_nat
    fun i ↦ ((isNaturalIdempotent_iff _ _).mp (he_idem i)).1

/-- Positive `1`-dimensional `ℚ` witness for repaired Corollary 103:
`OfMatrix (diagMatrix (Fin 1) ℚ)` satisfies full scalar-orbit ramification and is `1`-surnatural,
`1`-innatural, and `(1, 1)`-binatural. -/
theorem cor103_diagMatrix_fin1_rat_witness :
    let M := EvolutionAlgebra.diagMatrix (Fin 1) ℚ
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    RamifiesInsideSelfInOneStep (Set.range b) (Set.range b) ∧
      (∀ (s : Set A) (c : Module.Basis s ℚ A), EvolutionAlgebra.IsNaturalBasis c →
        ∃ t : Fin 1 → ℚˣ, RamifiesInsideSelfInOneStep (Set.range c)
          (Set.range fun i : Fin 1 ↦ (t i : ℚ) • b i)) ∧
      IsNSurnaturalForIdemp ℚ A 1 ∧
      IsNInnaturalForIdemp ℚ A 1 ∧
      IsNMBinaturalForIdemp ℚ A 1 1 := by
  intro M A b
  have : FiniteDimensional ℚ A := Module.Finite.of_basis b
  have hfin : Module.finrank ℚ A = 1 := by simp [A, EvolutionAlgebra.finrank_ofMatrix]
  obtain ⟨hdiag, hself, horbit, _⟩ := diagMatrix_all_naturalBases_ramify_orbit 1 ℚ
  obtain ⟨_, _, hsur, hle1, _⟩ := cor103_repaired_of_diag_orbit ℚ A b
    (EvolutionAlgebra.isNaturalBasis_stdBasis M) hdiag horbit
  obtain ⟨hin, hbi⟩ := hle1 (by omega)
  rw [hfin] at hsur hbi
  exact ⟨hself, horbit, hsur, hin, hbi⟩

/-- `2`-dimensional `ℚ` witness for repaired Corollary 103:
`OfMatrix (diagMatrix (Fin 2) ℚ)` satisfies full scalar-orbit ramification and is `2`-surnatural,
yet is neither `1`-innatural nor `(2, 1)`-binatural. -/
theorem cor103_diagMatrix_fin2_rat_witness :
    let M := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    RamifiesInsideSelfInOneStep (Set.range b) (Set.range b) ∧
      (∀ (s : Set A) (c : Module.Basis s ℚ A), EvolutionAlgebra.IsNaturalBasis c →
        ∃ t : Fin 2 → ℚˣ, RamifiesInsideSelfInOneStep (Set.range c)
          (Set.range fun i : Fin 2 ↦ (t i : ℚ) • b i)) ∧
      IsNSurnaturalForIdemp ℚ A 2 ∧
      ¬ IsNInnaturalForIdemp ℚ A 1 ∧
      ¬ IsNMBinaturalForIdemp ℚ A 2 1 := by
  intro M A b
  have : FiniteDimensional ℚ A := Module.Finite.of_basis b
  have hfin : Module.finrank ℚ A = 2 := by simp [A, EvolutionAlgebra.finrank_ofMatrix]
  obtain ⟨hdiag, hself, horbit, _⟩ := diagMatrix_all_naturalBases_ramify_orbit 2 ℚ
  obtain ⟨_, _, hsur, _, hge2⟩ := cor103_repaired_of_diag_orbit ℚ A b
    (EvolutionAlgebra.isNaturalBasis_stdBasis M) hdiag horbit
  obtain ⟨hnot_in, hnot_bi⟩ := hge2 (by omega)
  rw [hfin] at hsur hnot_bi
  exact ⟨hself, horbit, hsur, hnot_in, hnot_bi⟩

end NMResults

end NMNaturalForIdempotents


end Papers.arxiv_2505_01444
