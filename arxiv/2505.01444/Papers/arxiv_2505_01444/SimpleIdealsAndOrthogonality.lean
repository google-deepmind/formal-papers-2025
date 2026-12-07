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

public import Papers.arxiv_2505_01444.SocleAndIdempotents
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple Ideals, Coherent Choices, and Orthogonal Complements

This module formalizes the first part of Section 4.2 (`main.tex` lines 984–1068) of Alejandro
González Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`) under
standard Lean axioms: `g;f`-idemelements, annihilator sumspans (`snzsc`), and simple ideals up
to Theorem 80.

## Main declarations

- **`g;f`-idemelements and annihilator sumspans**: `IsGFIdemelement`, `gfCounterAlg`,
  `not_idempotent_sqrt_gf_idemelement_witness`, `isIdempotent_of_isGFIdemelement_repaired`,
  `isMinimalIdempotent_of_isGFIdemelement_repaired`, `lann`, `autolann`, `idem`, `minidem`,
  `sumSpanN`, `sumSpan`, `sumSpanWithN`, `sumSpanWith`, `snzsc`,
  `mem_snzsc_isMinimalIdempotent`, `snzsc_diag_fin2_rat_witness`.
- **Simple ideals and Theorem 80**: `IsSimpleIdeal`, `IsMinimalIdeallySimple`,
  `IsEvolMinimalIdeallySimple`, `IsEvolMinimalIdeallySimpleNonZeroMul`, `SubmoduleOrth`,
  `IsOrthogonalComplement`, `finrank_eq_one_of_isMinimalIdeal_le_annihilator`,
  `isEvolMinimalIdeallySimpleNonZeroMul_prod`, `isSimpleIdeal_of_isExtEvolutionIdeal`,
  `isSimpleIdeal_of_isExtEvolutionIdeal_zero_witness`,
  `isSimpleIdeal_of_isMinimalIdeal_of_twoSidedOrth`, `ex1056Matrix`, `ex1056Ideal`,
  `isMinimalEvolutionIdeal_ex1056Ideal`, `not_isSimpleIdeal_ex1056Ideal`, `SimpleEvolHasIdemp`,
  `simpleEvolHasIdemp_one`, `simpleEvolHasIdemp_of_isRealClosed`,
  `simpleEvolHasIdemp_of_isAlgClosed`, `hasMinIdGenByIdemp_of_isFSEANI`,
  `hasMinIdGenByIdemp_of_simpleEvolHasIdemp`.

## Source correspondence

`main.tex`, Section 4.2 (lines 984–1068): Def 69, Props
70–71 L984–1004; Def 72, Not 73 L1014, Def 74, Thm 75
L1008–1036; Def 76, L1044, Ex 77 L1046, Rem 78 L1050, Ex 79 L1056, Thm 80 L1040–1068.

## Formalization notes

- Propositions 70–71 (lines 990–1004): taking `r` with
  `r ^ 2 = g / (g ^ 2 * f + g ^ 2)` yields `(r • a) * (r • a) = a` rather than `r • a` whenever
  `r ≠ 1` and `a ≠ 0` (`not_idempotent_sqrt_gf_idemelement_witness` on `gfCounterAlg`); the
  repaired idempotent scalar is `r = g / (g ^ 2 * f + g ^ 2)` (`(g * f + g)⁻¹`) with no square
  root.
- Remark L1050 (`main.tex` lines 1050–1052):
  1. Part 1 requires nonzero multiplication `I² ≠ 0` (since `NonAssocAlgebra.IsSimple` requires
     `IsNonZeroMul`): on `OfMatrix (0 : Matrix (Fin 1) (Fin 1) K)`, `⊤` is a minimal extension
     evolution ideal with orthogonal complement `⊥` that is not simple
     (`isSimpleIdeal_of_isExtEvolutionIdeal_zero_witness`).
  2. Part 2 additionally requires two-sided orthogonality (`E ⊥ I` and `I ⊥ E`) in general
     non-commutative algebras (`isSimpleIdeal_of_isMinimalIdeal_of_twoSidedOrth`; see
     `not_isSimpleIdeal_thm88Part1_p1Ideal` in `OrthogonalBipartiteBases` for a minimal
     nonzero-product ideal with a one-sided orthogonal complement that is not simple).
-/

public section

open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2505_01444

/-! ### 1. `g;f`-idemelements and annihilator sumspans -/

section GFIdemelements

/-- An element `a : A` is a `g;f`-idemelement if it is a `g`-multiple of a sum of `m` distinct
nonzero idempotents `e₀, ..., e_{m-1}` whose off-diagonal pairwise products hit each `f • e k`
uniquely and vanish otherwise. -/
def IsGFIdemelement (K : Type*) {A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (a : A) (g f : K) : Prop :=
  ∃ (m : ℕ) (e : Fin m → A), Function.Injective e ∧
    (∀ i, NonAssocAlgebra.IsNonzeroIdempotent (e i)) ∧
    a = ∑ i, g • e i ∧
    (∀ k : Fin m, ∃! p : {q : Fin m × Fin m // q.1 ≠ q.2}, e p.1.1 * e p.1.2 = f • e k) ∧
    ∀ q : {q : Fin m × Fin m // q.1 ≠ q.2},
      (∀ k : Fin m, e q.1.1 * e q.1.2 ≠ f • e k) → e q.1.1 * e q.1.2 = 0

theorem isGFIdemelement_def (K : Type*) {A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (a : A) (g f : K) :
    IsGFIdemelement K a g f =
      (∃ (m : ℕ) (e : Fin m → A), Function.Injective e ∧
        (∀ i, NonAssocAlgebra.IsNonzeroIdempotent (e i)) ∧
        a = ∑ i, g • e i ∧
        (∀ k : Fin m, ∃! p : {q : Fin m × Fin m // q.1 ≠ q.2}, e p.1.1 * e p.1.2 = f • e k) ∧
        ∀ q : {q : Fin m × Fin m // q.1 ≠ q.2},
          (∀ k : Fin m, e q.1.1 * e q.1.2 ≠ f • e k) → e q.1.1 * e q.1.2 = 0) := by rfl

@[grind =] theorem isGFIdemelement_iff (K : Type*) {A : Type*} [Semiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] (a : A) (g f : K) :
    IsGFIdemelement K a g f ↔
      ∃ (m : ℕ) (e : Fin m → A), Function.Injective e ∧
        (∀ i, NonAssocAlgebra.IsNonzeroIdempotent (e i)) ∧
        a = ∑ i, g • e i ∧
        (∀ k : Fin m, ∃! p : {q : Fin m × Fin m // q.1 ≠ q.2}, e p.1.1 * e p.1.2 = f • e k) ∧
        ∀ q : {q : Fin m × Fin m // q.1 ≠ q.2},
          (∀ k : Fin m, e q.1.1 * e q.1.2 ≠ f • e k) → e q.1.1 * e q.1.2 = 0 := Iff.rfl

theorem IsGFIdemelement.ne_zero_params {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {a : A} {g f : K} (ha : a ≠ 0) (hgf : IsGFIdemelement K a g f) :
    g ≠ 0 ∧ f ≠ 0 := by
  rcases hgf with ⟨m, e, _, _, ha_eq, huniq, hrest⟩
  have hm0 : m ≠ 0 := by
    rintro rfl; apply ha; simpa using ha_eq
  have hg : g ≠ 0 := by
    rintro rfl; apply ha; simpa using ha_eq
  have hf : f ≠ 0 := by
    intro hf0
    have h0 : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨p, hp_eq, hp_uniq⟩ := huniq ⟨0, h0⟩
    rw [hf0, zero_smul] at hp_eq hp_uniq
    let q : {q : Fin m × Fin m // q.1 ≠ q.2} := ⟨(p.1.2, p.1.1), p.2.symm⟩
    have hq0 : e q.1.1 * e q.1.2 = 0 := by
      by_cases hex : ∃ k : Fin m, e q.1.1 * e q.1.2 = f • e k
      · obtain ⟨k, hk⟩ := hex; rwa [hf0, zero_smul] at hk
      · push Not at hex; exact hrest q hex
    have hqp : q = p := hp_uniq q hq0
    have h1 : p.1.2 = p.1.1 := congrArg (fun x : {q : Fin m × Fin m // q.1 ≠ q.2} ↦ x.1.1) hqp
    exact p.2 h1.symm
  exact ⟨hg, hf⟩

theorem IsGFIdemelement.mul_self_eq {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {a : A} {g f : K} (hgf : IsGFIdemelement K a g f) (hf : f ≠ 0) :
    a * a = (g * f + g) • a := by
  classical
  rcases hgf with ⟨m, e, he_inj, he_idem, rfl, huniq, hrest⟩
  have hmap : ∀ k : Fin m, ∃ p : {q : Fin m × Fin m // q.1 ≠ q.2},
      e p.1.1 * e p.1.2 = f • e k ∧
      ∀ p', e p'.1.1 * e p'.1.2 = f • e k → p' = p :=
    fun k ↦ by obtain ⟨p, hp, hpu⟩ := huniq k; exact ⟨p, hp, hpu⟩
  choose p hp_eq hp_uniq using hmap
  have hp_inj : Function.Injective p := fun k₁ k₂ hpk ↦ by
    have hfe : f • e k₁ = f • e k₂ := by rw [← hp_eq k₁, ← hp_eq k₂, hpk]
    exact he_inj ((smul_right_inj hf).mp hfe)
  have hsum_off : (∑ q : {q : Fin m × Fin m // q.1 ≠ q.2}, e q.1.1 * e q.1.2) =
      ∑ k : Fin m, f • e k := by
    have hsub : Finset.image p Finset.univ ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ q ∈ (Finset.univ : Finset {q : Fin m × Fin m // q.1 ≠ q.2}),
        q ∉ Finset.image p Finset.univ → e q.1.1 * e q.1.2 = 0 := by
      intro q _ hq
      apply hrest q
      intro k hk
      exact hq (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (hp_uniq k q hk).symm⟩)
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hp_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ hp_eq k
  have hsum_all : (∑ i : Fin m, ∑ j : Fin m, e i * e j) =
      ∑ k : Fin m, (f + 1) • e k := by
    have hprod : (∑ i : Fin m, ∑ j : Fin m, e i * e j) =
        ∑ q : Fin m × Fin m, e q.1 * e q.2 :=
      (Fintype.sum_prod_type (fun q : Fin m × Fin m ↦ e q.1 * e q.2)).symm
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin m × Fin m ↦ q.1 = q.2)]
    have hdiag : (∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 = q.2), e q.1 * e q.2) =
        ∑ k : Fin m, e k := by
      rw [Finset.sum_filter]
      calc (∑ q : Fin m × Fin m, if q.1 = q.2 then e q.1 * e q.2 else 0)
          = ∑ i : Fin m, ∑ j : Fin m, if i = j then e i * e j else 0 :=
            Fintype.sum_prod_type _
        _ = ∑ i : Fin m, e i * e i := Finset.sum_congr rfl fun i _ ↦ by simp
        _ = ∑ k : Fin m, e k := Finset.sum_congr rfl fun k _ ↦ (he_idem k).2
    have hoff : (∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ ¬ q.1 = q.2), e q.1 * e q.2) =
        ∑ q : {q : Fin m × Fin m // q.1 ≠ q.2}, e q.1.1 * e q.1.2 := by
      refine Finset.sum_subtype (Finset.univ.filter (fun q : Fin m × Fin m ↦ ¬ q.1 = q.2))
        (fun _ ↦ by simp) (fun q ↦ e q.1 * e q.2)
    rw [hdiag, hoff, hsum_off, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [add_smul, one_smul]
  calc (∑ i : Fin m, g • e i) * (∑ j : Fin m, g • e j)
      = ∑ i : Fin m, (g • e i) * (∑ j : Fin m, g • e j) := Finset.sum_mul _ _ _
    _ = ∑ i : Fin m, ∑ j : Fin m, (g * g) • (e i * e j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (g * g) • ∑ i : Fin m, ∑ j : Fin m, e i * e j := by
        simp_rw [← Finset.smul_sum]
    _ = (g * g) • ∑ k : Fin m, (f + 1) • e k := by rw [hsum_all]
    _ = ∑ k : Fin m, (g * f + g) • (g • e k) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, smul_smul]; congr 1; ring
    _ = (g * f + g) • ∑ k : Fin m, g • e k := Finset.smul_sum.symm

/-- Sharp repaired scalar-multiple idempotent theorem for `g;f`-idemelements. -/
theorem isIdempotent_of_isGFIdemelement_repaired {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {a : A} {g f : K} (hgf : IsGFIdemelement K a g f) (hf : f ≠ 0) (hg : g ≠ 0)
    (hden : g ^ 2 * f + g ^ 2 ≠ 0) :
    let r : K := g / (g ^ 2 * f + g ^ 2)
    (r • a) * (r • a) = r • a := by
  intro r
  have hmul : a * a = (g * f + g) • a := hgf.mul_self_eq hf
  have hr : r * (g * f + g) = 1 := by
    have hfac : g ^ 2 * f + g ^ 2 = (g * f + g) * g := by ring
    have hgf0 : g * f + g ≠ 0 := left_ne_zero_of_mul (hfac ▸ hden)
    dsimp only [r]; rw [hfac, div_mul_eq_mul_div, mul_comm g (g * f + g),
      div_self (mul_ne_zero hgf0 hg)]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hmul, smul_smul, mul_assoc, hr, mul_one]

/-- Sharp repaired minimal-ideal idempotent generator theorem for `g;f`-idemelements. -/
theorem isMinimalIdempotent_of_isGFIdemelement_repaired {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {I : Submodule K A} (hI : IsMinimalIdeal K I) {a : A} (haI : a ∈ I) (ha0 : a ≠ 0)
    {g f : K} (hgf : IsGFIdemelement K a g f) (hden : g ^ 2 * f + g ^ 2 ≠ 0) :
    let r : K := g / (g ^ 2 * f + g ^ 2)
    NonAssocAlgebra.IsNonzeroIdempotent (r • a) ∧
      IsMinimalIdempotent K (r • a) ∧ tidSpan K {r • a} = I := by
  intro r
  obtain ⟨hg, hf⟩ := hgf.ne_zero_params ha0
  have hidem : (r • a) * (r • a) = r • a :=
    isIdempotent_of_isGFIdemelement_repaired hgf hf hg hden
  have hr0 : r ≠ 0 := div_ne_zero hg hden
  have hne : r • a ≠ 0 := smul_ne_zero hr0 ha0
  have htid : tidSpan K {r • a} = I :=
    tidSpan_singleton_eq_of_isMinimalIdeal hI (I.smul_mem r haI) hne
  exact ⟨⟨hne, hidem⟩, (isMinimalIdempotent_iff K _).mpr ⟨hidem, htid ▸ hI⟩, htid⟩

/-- 3D simple `ℚ`-algebra with cyclic basis multiplication `e₀² = e₀, e₁² = e₁, e₂² = e₂`,
`e₀ e₁ = e₀, e₁ e₂ = e₁, e₂ e₀ = e₂`, and all other basis products `0`. -/
@[expose] def gfCounterAlg : Type := Fin 3 → ℚ

instance : AddCommGroup gfCounterAlg := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))
instance : Module ℚ gfCounterAlg := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

instance : Mul gfCounterAlg where
  mul u v i :=
    if i = 0 then u 0 * (v 0 + v 1)
    else if i = 1 then u 1 * (v 1 + v 2)
    else u 2 * (v 2 + v 0)

@[simp] private lemma gfCounterAlg_mul_apply (u v : gfCounterAlg) (i : Fin 3) :
    (u * v) i =
      if i = 0 then u 0 * (v 0 + v 1)
      else if i = 1 then u 1 * (v 1 + v 2)
      else u 2 * (v 2 + v 0) := rfl

private lemma gfCounterAlg_zero_apply (i : Fin 3) : (0 : gfCounterAlg) i = 0 := rfl
private lemma gfCounterAlg_add_apply (u v : gfCounterAlg) (i : Fin 3) :
    (u + v) i = u i + v i := rfl
private lemma gfCounterAlg_smul_apply (r : ℚ) (u : gfCounterAlg) (i : Fin 3) :
    (r • u) i = r * u i := rfl

instance : NonUnitalNonAssocRing gfCounterAlg where
  left_distrib u v w := funext fun i ↦ by
    fin_cases i <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_add_apply] <;> ring
  right_distrib u v w := funext fun i ↦ by
    fin_cases i <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_add_apply] <;> ring
  zero_mul v := funext fun i ↦ by
    fin_cases i <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_zero_apply]
  mul_zero u := funext fun i ↦ by
    fin_cases i <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_zero_apply]

instance : IsScalarTower ℚ gfCounterAlg gfCounterAlg where
  smul_assoc r u v := funext fun i ↦ by
    fin_cases i <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_smul_apply] <;> ring

instance : SMulCommClass ℚ gfCounterAlg gfCounterAlg where
  smul_comm r u v := funext fun i ↦ by
    fin_cases i <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_smul_apply] <;> ring

/-- Canonical basis vector `e_i` of `gfCounterAlg`. -/
def gfE (i : Fin 3) : gfCounterAlg := fun j ↦ if j = i then 1 else 0

@[simp] theorem gfE_apply (i j : Fin 3) : gfE i j = if j = i then 1 else 0 := by rfl

private lemma gfE_inj : Function.Injective gfE := fun i j hij ↦ by
  by_contra hne
  have h := congrFun hij i
  simp [hne] at h

private lemma gfE_mul (i j : Fin 3) :
    gfE i * gfE j =
      if i = j then gfE i
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then gfE i
      else 0 := funext fun k ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [gfCounterAlg_mul_apply, gfCounterAlg_zero_apply]

private lemma gfE_ne_one_smul {i j : Fin 3} (hij : i ≠ j) :
    gfE i ≠ (1 : ℚ) • gfE j := fun h ↦ by
  have hi := congrFun h i
  simp [gfCounterAlg_smul_apply, hij] at hi

private lemma zero_ne_one_smul_gfE (j : Fin 3) :
    (0 : gfCounterAlg) ≠ (1 : ℚ) • gfE j := fun h ↦ by
  have hj := congrFun h j
  simp [gfCounterAlg_zero_apply, gfCounterAlg_smul_apply] at hj

/-- Refutation of the literal square-root statement in Propositions 70–71: on
the 3D simple `ℚ`-algebra `gfCounterAlg`, `a = 2 • (gfE 0 + gfE 1 + gfE 2)` is a nonzero
`2;1`-idemelement in the minimal ideal `⊤`, and `r = 1 / 2` satisfies
`r ^ 2 = 2 / (2 ^ 2 * 1 + 2 ^ 2)`, yet `(r • a) * (r • a) ≠ r • a`. -/
theorem not_idempotent_sqrt_gf_idemelement_witness :
    let a : gfCounterAlg := (2 : ℚ) • (gfE 0 + gfE 1 + gfE 2)
    let r : ℚ := 1 / 2
    IsMinimalIdeal ℚ (⊤ : Submodule ℚ gfCounterAlg) ∧
      a ∈ (⊤ : Submodule ℚ gfCounterAlg) ∧
      a ≠ 0 ∧
      IsGFIdemelement ℚ a 2 1 ∧
      r ^ 2 = (2 : ℚ) / ((2 : ℚ) ^ 2 * 1 + (2 : ℚ) ^ 2) ∧
      (r • a) * (r • a) ≠ r • a := by
  intro a r
  have hS : NonAssocAlgebra.IsSimple ℚ gfCounterAlg := by
    refine ⟨⟨gfE 0, gfE 0, fun h ↦ by
      have h0 := congrFun (h ▸ gfE_mul 0 0) 0
      simp [gfCounterAlg_zero_apply] at h0⟩, fun J hJ ↦ ?_⟩
    by_cases hbot : J = ⊥
    · exact Or.inl hbot
    · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
      have hex : ∃ w ∈ J, w ≠ 0 := by
        by_contra h; push Not at h
        exact hbot (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot ℚ).mpr (h y hy))
      obtain ⟨w, hwJ, hw0⟩ := hex
      have hcoord : ∃ i : Fin 3, w i ≠ 0 := by
        by_contra h; push Not at h; exact hw0 (funext h)
      obtain ⟨i₀, hi₀⟩ := hcoord
      have he_mem : ∀ i : Fin 3, gfE i ∈ J → ∀ j : Fin 3, gfE j ∈ J := by
        have hstep : ∀ k : Fin 3, gfE k ∈ J →
            gfE (if k = 0 then 2 else if k = 1 then 0 else 1) ∈ J := fun k hk ↦ by
          fin_cases k
          · have h := hJ.1 (gfE 2) _ hk; rw [gfE_mul] at h; simpa using h
          · have h := hJ.1 (gfE 0) _ hk; rw [gfE_mul] at h; simpa using h
          · have h := hJ.1 (gfE 1) _ hk; rw [gfE_mul] at h; simpa using h
        intro i hi j
        fin_cases i
        · have h2 : gfE 2 ∈ J := by simpa using hstep 0 hi
          have h1 : gfE 1 ∈ J := by simpa using hstep 2 h2
          fin_cases j; exacts [hi, h1, h2]
        · have h0 : gfE 0 ∈ J := by simpa using hstep 1 hi
          have h2 : gfE 2 ∈ J := by simpa using hstep 0 h0
          fin_cases j; exacts [h0, hi, h2]
        · have h1 : gfE 1 ∈ J := by simpa using hstep 2 hi
          have h0 : gfE 0 ∈ J := by simpa using hstep 1 h1
          fin_cases j; exacts [h0, h1, hi]
      have hi₀_mem : gfE i₀ ∈ J := by
        have hm := hJ.1 (gfE i₀) _ (hJ.2 w hwJ (gfE i₀))
        have heq : gfE i₀ * (w * gfE i₀) = w i₀ • gfE i₀ := funext fun k ↦ by
          fin_cases i₀ <;> fin_cases k <;> simp [gfCounterAlg_mul_apply, gfCounterAlg_smul_apply]
        rw [heq] at hm
        have hm' := J.smul_mem (w i₀)⁻¹ hm
        rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at hm'
      have hx_eq : x = x 0 • gfE 0 + x 1 • gfE 1 + x 2 • gfE 2 := funext fun k ↦ by
        fin_cases k <;> simp [gfCounterAlg_add_apply, gfCounterAlg_smul_apply]
      rw [hx_eq]
      exact J.add_mem (J.add_mem (J.smul_mem _ (he_mem i₀ hi₀_mem 0))
        (J.smul_mem _ (he_mem i₀ hi₀_mem 1))) (J.smul_mem _ (he_mem i₀ hi₀_mem 2))
  have hmin : IsMinimalIdeal ℚ (⊤ : Submodule ℚ gfCounterAlg) :=
    (isMinimalIdeal_top_iff_isSimple hS.1).mpr hS
  have ha0 : a ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [a, gfCounterAlg_smul_apply, gfCounterAlg_add_apply, gfCounterAlg_zero_apply] at h0
  have hgf : IsGFIdemelement ℚ a 2 1 := by
    refine ⟨3, gfE, gfE_inj, fun i ↦ ⟨fun h ↦ by
      have hi := congrFun h i
      simp [gfCounterAlg_zero_apply] at hi, by rw [gfE_mul]; simp⟩, ?_, ?_, ?_⟩
    · simp only [a, Fin.sum_univ_three, smul_add, add_assoc]
    · intro k
      fin_cases k
      · refine ⟨⟨(0, 1), by decide⟩, by simp [gfE_mul], ?_⟩
        rintro ⟨⟨i, j⟩, hij⟩ hq
        fin_cases i <;> fin_cases j <;> dsimp only at hij hq <;>
          first | exact absurd rfl hij | rfl | (rw [gfE_mul] at hq; simp only [Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_and] at hq; first
            | exact absurd hq (zero_ne_one_smul_gfE _)
            | exact absurd hq (gfE_ne_one_smul (by decide)))
      · refine ⟨⟨(1, 2), by decide⟩, by simp [gfE_mul], ?_⟩
        rintro ⟨⟨i, j⟩, hij⟩ hq
        fin_cases i <;> fin_cases j <;> dsimp only at hij hq <;>
          first | exact absurd rfl hij | rfl | (rw [gfE_mul] at hq; simp only [Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_and] at hq; first
            | exact absurd hq (zero_ne_one_smul_gfE _)
            | exact absurd hq (gfE_ne_one_smul (by decide)))
      · refine ⟨⟨(2, 0), by decide⟩, by simp [gfE_mul], ?_⟩
        rintro ⟨⟨i, j⟩, hij⟩ hq
        fin_cases i <;> fin_cases j <;> dsimp only at hij hq <;>
          first | exact absurd rfl hij | rfl | (rw [gfE_mul] at hq; simp only [Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_and] at hq; first
            | exact absurd hq (zero_ne_one_smul_gfE _)
            | exact absurd hq (gfE_ne_one_smul (by decide)))
    · rintro ⟨⟨i, j⟩, hij⟩ hrest
      fin_cases i <;> fin_cases j <;> simp at hij <;> rw [gfE_mul]
      · exfalso; exact hrest 0 (by simp [gfE_mul])
      · simp
      · simp
      · exfalso; exact hrest 1 (by simp [gfE_mul])
      · exfalso; exact hrest 2 (by simp [gfE_mul])
      · simp
  refine ⟨hmin, Submodule.mem_top, ha0, hgf, by norm_num [r], fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  simp [a, r, gfCounterAlg_mul_apply, gfCounterAlg_smul_apply, gfCounterAlg_add_apply] at h0

end GFIdemelements

section SumSpansAndSNZSC

variable (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- Left annihilator of a family `ℰ` of subsets inside `U`:
`lann U ℰ = {u ∈ U | ∀ F ∈ ℰ, ∀ x ∈ F, u * x = 0}`. -/
def lann (U : Set A) (ℰ : Set (Set A)) : Set A :=
  {u ∈ U | ∀ F ∈ ℰ, ∀ x ∈ F, u * x = 0}

/-- Left autoannihilator for products of a family `ℰ`:
`autolann ℰ = ⋃ E ∈ ℰ, lann E (ℰ \ {E})`. -/
def autolann (ℰ : Set (Set A)) : Set A :=
  ⋃ E ∈ ℰ, lann A E (ℰ \ {E})

/-- Set of nonzero idempotents of `A` lying in `E`. -/
def idem (E : Set A) : Set A := {e ∈ E | e ≠ 0 ∧ e * e = e}

/-- Set of minimal idempotents of `A` lying in `E`. -/
def minidem (E : Set A) : Set A := {e ∈ E | IsMinimalIdempotent K e}

/-- `n`-fold finite sum span `sumSpanN E n` (`∑ i : Fin n, f i` with `f i ∈ E`). -/
def sumSpanN (E : Set A) (n : ℕ) : Set A :=
  {s : A | ∃ f : Fin n → A, (∀ i, f i ∈ E) ∧ s = ∑ i, f i}

/-- Full finite sum span `sumSpan E = ⋃ n, sumSpanN E n`. -/
def sumSpan (E : Set A) : Set A := ⋃ n : ℕ, sumSpanN A E n

/-- `ℰ`-separated `n`-fold sum span `sumSpanWithN ℰ E n`: sums of `n` elements of `E` picking
at most one summand from each `F ∈ ℰ`. -/
def sumSpanWithN (ℰ : Set (Set A)) (E : Set A) (n : ℕ) : Set A :=
  {s : A | ∃ f : Fin n → A, (∀ i, f i ∈ E) ∧
    (∀ F ∈ ℰ, ∀ i j : Fin n, f i ∈ F → f j ∈ F → i = j) ∧ s = ∑ i, f i}

/-- Full `ℰ`-separated sum span `sumSpanWith ℰ E = ⋃ n, sumSpanWithN ℰ E n`. -/
def sumSpanWith (ℰ : Set (Set A)) (E : Set A) : Set A :=
  ⋃ n : ℕ, sumSpanWithN A ℰ E n

/-- Set in `I` of nonzero sum combinations of `B` following the nullity in `ℰ`:
`(I ∩ sumSpanWith ℰ (B ∩ autolann ℰ)) \ {0}`. -/
def snzsc (I B : Set A) (ℰ : Set (Set A)) : Set A :=
  (I ∩ sumSpanWith A ℰ (B ∩ autolann A ℰ)) \ {0}

theorem lann_def (U : Set A) (ℰ : Set (Set A)) :
    lann A U ℰ = {u ∈ U | ∀ F ∈ ℰ, ∀ x ∈ F, u * x = 0} := by rfl
@[grind =] theorem mem_lann_iff (U : Set A) (ℰ : Set (Set A)) (u : A) :
    u ∈ lann A U ℰ ↔ u ∈ U ∧ ∀ F ∈ ℰ, ∀ x ∈ F, u * x = 0 := Iff.rfl

theorem autolann_def (ℰ : Set (Set A)) :
    autolann A ℰ = ⋃ E ∈ ℰ, lann A E (ℰ \ {E}) := by rfl
@[grind =] theorem mem_autolann_iff (ℰ : Set (Set A)) (u : A) :
    u ∈ autolann A ℰ ↔ ∃ E ∈ ℰ, u ∈ E ∧ ∀ F ∈ ℰ, F ≠ E → ∀ x ∈ F, u * x = 0 := by
  simp only [autolann, Set.mem_iUnion, mem_lann_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    and_imp, exists_prop]

theorem idem_def (E : Set A) : idem A E = {e ∈ E | e ≠ 0 ∧ e * e = e} := by rfl
@[grind =] theorem mem_idem_iff (E : Set A) (e : A) :
    e ∈ idem A E ↔ e ∈ E ∧ e ≠ 0 ∧ e * e = e := Iff.rfl

theorem minidem_def (E : Set A) : minidem K A E = {e ∈ E | IsMinimalIdempotent K e} := by rfl
@[grind =] theorem mem_minidem_iff (E : Set A) (e : A) :
    e ∈ minidem K A E ↔ e ∈ E ∧ IsMinimalIdempotent K e := Iff.rfl

theorem sumSpanN_def (E : Set A) (n : ℕ) :
    sumSpanN A E n = {s : A | ∃ f : Fin n → A, (∀ i, f i ∈ E) ∧ s = ∑ i, f i} := by rfl
theorem sumSpan_def (E : Set A) : sumSpan A E = ⋃ n : ℕ, sumSpanN A E n := by rfl
theorem sumSpanWithN_def (ℰ : Set (Set A)) (E : Set A) (n : ℕ) :
    sumSpanWithN A ℰ E n = {s : A | ∃ f : Fin n → A, (∀ i, f i ∈ E) ∧
      (∀ F ∈ ℰ, ∀ i j : Fin n, f i ∈ F → f j ∈ F → i = j) ∧ s = ∑ i, f i} := by rfl
theorem sumSpanWith_def (ℰ : Set (Set A)) (E : Set A) :
    sumSpanWith A ℰ E = ⋃ n : ℕ, sumSpanWithN A ℰ E n := by rfl
theorem snzsc_def (I B : Set A) (ℰ : Set (Set A)) :
    snzsc A I B ℰ = (I ∩ sumSpanWith A ℰ (B ∩ autolann A ℰ)) \ {0} := by rfl

@[grind =] theorem mem_snzsc_iff (I B : Set A) (ℰ : Set (Set A)) (e : A) :
    e ∈ snzsc A I B ℰ ↔ e ∈ I ∧ e ∈ sumSpanWith A ℰ (B ∩ autolann A ℰ) ∧ e ≠ 0 := by
  simp only [snzsc, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff, and_assoc]

variable {K A}

/-- Every element in `snzsc I (idem Set.univ) ℰ` inside a minimal ideal `I` is a nonzero
idempotent generating `I`. -/
theorem mem_snzsc_isMinimalIdempotent {I : Submodule K A} (hI : IsMinimalIdeal K I)
    {ℰ : Set (Set A)} {e : A} (he : e ∈ snzsc A (I : Set A) (idem A Set.univ) ℰ) :
    e ∈ I ∧ NonAssocAlgebra.IsNonzeroIdempotent e ∧
      IsMinimalIdempotent K e ∧ tidSpan K {e} = I := by
  rw [mem_snzsc_iff] at he
  rcases he with ⟨heI, he_sum, he0⟩
  rcases Set.mem_iUnion.mp he_sum with ⟨n, f, hf_mem, hf_uniq, rfl⟩
  have hfi_idem : ∀ i : Fin n, f i * f i = f i := fun i ↦ (hf_mem i).1.2.2
  have hfi_mul_ne : ∀ i j : Fin n, i ≠ j → f i * f j = 0 := fun i j hij ↦ by
    obtain ⟨E, hE, hfiE, hE_ann⟩ := (mem_autolann_iff A ℰ (f i)).mp (hf_mem i).2
    obtain ⟨F, hF, hfjF, _⟩ := (mem_autolann_iff A ℰ (f j)).mp (hf_mem j).2
    have hEF : F ≠ E := fun h ↦ hij (hf_uniq E hE i j hfiE (h ▸ hfjF))
    exact hE_ann F hF hEF (f j) hfjF
  have hsq : (∑ i : Fin n, f i) * (∑ j : Fin n, f j) = ∑ i : Fin n, f i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hfi_idem i
    · intro j _ hji; exact hfi_mul_ne i j hji.symm
    · intro hnm; exact (hnm (Finset.mem_univ i)).elim
  have htid : tidSpan K {∑ i : Fin n, f i} = I :=
    tidSpan_singleton_eq_of_isMinimalIdeal hI heI he0
  exact ⟨heI, ⟨he0, hsq⟩, (isMinimalIdempotent_iff K _).mpr ⟨hsq, htid ▸ hI⟩, htid⟩

/-- Variant of `mem_snzsc_isMinimalIdempotent` for `snzsc I Set.univ ℰ` where every `F ∈ ℰ`
consists of nonzero idempotents. -/
theorem mem_snzsc_isMinimalIdempotent_of_subset {I : Submodule K A} (hI : IsMinimalIdeal K I)
    {ℰ : Set (Set A)} (hℰ : ∀ F ∈ ℰ, F ⊆ idem A Set.univ)
    {e : A} (he : e ∈ snzsc A (I : Set A) Set.univ ℰ) :
    e ∈ I ∧ NonAssocAlgebra.IsNonzeroIdempotent e ∧
      IsMinimalIdempotent K e ∧ tidSpan K {e} = I := by
  rw [mem_snzsc_iff] at he
  rcases he with ⟨heI, he_sum, he0⟩
  rcases Set.mem_iUnion.mp he_sum with ⟨n, f, hf_mem, hf_uniq, rfl⟩
  refine mem_snzsc_isMinimalIdempotent hI ((mem_snzsc_iff A _ _ _ _).mpr
    ⟨heI, Set.mem_iUnion.mpr ⟨n, f, fun i ↦ ?_, hf_uniq, rfl⟩, he0⟩)
  obtain ⟨E, hE, hfiE, _⟩ := (mem_autolann_iff A ℰ (f i)).mp (hf_mem i).2
  exact ⟨hℰ E hE hfiE, (hf_mem i).2⟩

/-- Joint non-vacuity witness for `mem_snzsc_isMinimalIdempotent` on
`OfMatrix (diagMatrix (Fin 2) ℚ)`. -/
theorem snzsc_diag_fin2_rat_witness :
    let ω := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
    let e0 := EvolutionAlgebra.stdBasis ω 0
    let e1 := EvolutionAlgebra.stdBasis ω 1
    let I : Submodule ℚ (EvolutionAlgebra.OfMatrix ω) := Submodule.span ℚ {e0}
    let ℰ : Set (Set (EvolutionAlgebra.OfMatrix ω)) := {{e0}, {e1}}
    IsMinimalIdeal ℚ I ∧ (∀ F ∈ ℰ, F.Nonempty ∧ F ⊆ idem (EvolutionAlgebra.OfMatrix ω) Set.univ) ∧
      e0 ∈ snzsc (EvolutionAlgebra.OfMatrix ω) (I : Set _)
        (idem (EvolutionAlgebra.OfMatrix ω) Set.univ) ℰ := by
  intro ω e0 e1 I ℰ
  have he0_idem : e0 * e0 = e0 := by
    funext i; fin_cases i <;> simp [e0, ω, EvolutionAlgebra.diagMatrix_apply]
  have he1_idem : e1 * e1 = e1 := by
    funext i; fin_cases i <;> simp [e1, ω, EvolutionAlgebra.diagMatrix_apply]
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [e0, EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h0
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [e1, EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h1
  have h01 : e0 * e1 = 0 :=
    EvolutionAlgebra.isNaturalBasis_stdBasis ω 0 1 (by decide)
  have hI_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ I := by
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [mul_smul_comm, (EvolutionAlgebra.isNaturalBasis_stdBasis ω).mul_basis_eq_smul_mul_self,
        he0_idem, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_mul_assoc, mul_comm,
        (EvolutionAlgebra.isNaturalBasis_stdBasis ω).mul_basis_eq_smul_mul_self,
        he0_idem, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hI_min : IsMinimalIdeal ℚ I := by
    rw [isMinimalIdeal_iff]
    refine ⟨fun hbot ↦ he0_ne ((Submodule.mem_bot ℚ).mp (hbot ▸ Submodule.subset_span rfl)),
      hI_id, fun J _ hJne hJI ↦ le_antisymm hJI (Submodule.span_le.mpr ?_)⟩
    rintro _ rfl
    have hex : ∃ w ∈ J, w ≠ 0 := by
      by_contra h; push Not at h
      exact hJne (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot ℚ).mpr (h y hy))
    obtain ⟨w, hwJ, hw0⟩ := hex
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hJI hwJ)
    have hr0 : r ≠ 0 := fun hr ↦ hw0 (by simp [hr])
    have hmem := J.smul_mem r⁻¹ hwJ
    rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at hmem
  refine ⟨hI_min, ?_, ?_⟩
  · rintro F (rfl | rfl)
    · exact ⟨⟨e0, rfl⟩, fun _ hx ↦ by subst hx; exact ⟨Set.mem_univ _, he0_ne, he0_idem⟩⟩
    · exact ⟨⟨e1, rfl⟩, fun _ hx ↦ by subst hx; exact ⟨Set.mem_univ _, he1_ne, he1_idem⟩⟩
  · rw [mem_snzsc_iff]
    refine ⟨Submodule.subset_span rfl, ?_, he0_ne⟩
    refine Set.mem_iUnion.mpr ⟨1, fun _ ↦ e0, fun _ ↦ ⟨⟨Set.mem_univ _, he0_ne, he0_idem⟩,
      (mem_autolann_iff _ ℰ e0).mpr ⟨{e0}, Or.inl rfl, rfl, fun F hF hne x hx ↦ ?_⟩⟩,
      fun F _ i j _ _ ↦ Subsingleton.elim i j, by simp⟩
    rcases hF with rfl | rfl
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.mp hx]; exact h01

end SumSpansAndSNZSC

/-! ### 2. Simple ideals and Theorem 80 -/

section SimpleIdeals

section SimpleDefs

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A two-sided ideal `I` of `A` is a simple ideal if it is simple as a non-unital `K`-algebra. -/
def IsSimpleIdeal (I : Submodule K A) : Prop :=
  ∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
    NonAssocAlgebra.IsSimple K (idealToSubalgebra hI)

/-- `A` is minimal-ideally simple if every minimal two-sided ideal of `A` is a simple ideal. -/
def IsMinimalIdeallySimple : Prop :=
  ∀ I : Submodule K A, IsMinimalIdeal K I → IsSimpleIdeal K A I

theorem isSimpleIdeal_def (I : Submodule K A) :
    IsSimpleIdeal K A I =
      (∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
        NonAssocAlgebra.IsSimple K (idealToSubalgebra hI)) := by rfl

@[grind =] theorem isSimpleIdeal_iff (I : Submodule K A) :
    IsSimpleIdeal K A I ↔
      ∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
        NonAssocAlgebra.IsSimple K (idealToSubalgebra hI) := Iff.rfl

theorem isMinimalIdeallySimple_def :
    IsMinimalIdeallySimple K A =
      (∀ I : Submodule K A, IsMinimalIdeal K I → IsSimpleIdeal K A I) := by rfl

@[grind =] theorem isMinimalIdeallySimple_iff :
    IsMinimalIdeallySimple K A ↔
      ∀ I : Submodule K A, IsMinimalIdeal K I → IsSimpleIdeal K A I := Iff.rfl

end SimpleDefs

section EvolSimpleDefs

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- `A` is evolution-minimal-ideally simple if every minimal ideal of `A` is a simple ideal
and an evolution ideal. -/
def IsEvolMinimalIdeallySimple : Prop :=
  ∀ I : Submodule K A, IsMinimalIdeal K I → IsSimpleIdeal K A I ∧ IsEvolutionIdeal K I

/-- `A` is evolution-minimal-ideally simple with nonzero product in its minimal ideals. -/
def IsEvolMinimalIdeallySimpleNonZeroMul : Prop :=
  ∀ I : Submodule K A, IsMinimalIdeal K I →
    (∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
      NonAssocAlgebra.IsSimple K (idealToSubalgebra hI) ∧
      NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra hI)) ∧
    IsEvolutionIdeal K I

theorem isEvolMinimalIdeallySimple_def :
    IsEvolMinimalIdeallySimple K A =
      (∀ I : Submodule K A, IsMinimalIdeal K I → IsSimpleIdeal K A I ∧ IsEvolutionIdeal K I) := by
  rfl

@[grind =] theorem isEvolMinimalIdeallySimple_iff :
    IsEvolMinimalIdeallySimple K A ↔
      ∀ I : Submodule K A, IsMinimalIdeal K I → IsSimpleIdeal K A I ∧ IsEvolutionIdeal K I :=
  Iff.rfl

theorem isEvolMinimalIdeallySimpleNonZeroMul_def :
    IsEvolMinimalIdeallySimpleNonZeroMul K A =
      (∀ I : Submodule K A, IsMinimalIdeal K I →
        (∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
          NonAssocAlgebra.IsSimple K (idealToSubalgebra hI) ∧
          NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra hI)) ∧
        IsEvolutionIdeal K I) := by rfl

@[grind =] theorem isEvolMinimalIdeallySimpleNonZeroMul_iff :
    IsEvolMinimalIdeallySimpleNonZeroMul K A ↔
      ∀ I : Submodule K A, IsMinimalIdeal K I →
        (∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
          NonAssocAlgebra.IsSimple K (idealToSubalgebra hI) ∧
          NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra hI)) ∧
        IsEvolutionIdeal K I := Iff.rfl

theorem isEvolMinimalIdeallySimple_iff_nonZeroMul :
    IsEvolMinimalIdeallySimple K A ↔ IsEvolMinimalIdeallySimpleNonZeroMul K A :=
  ⟨fun h I hI ↦ let ⟨⟨hid, hs⟩, hev⟩ := h I hI; ⟨⟨hid, hs, hs.1⟩, hev⟩,
   fun h I hI ↦ let ⟨⟨hid, hs, _⟩, hev⟩ := h I hI; ⟨⟨hid, hs⟩, hev⟩⟩

end EvolSimpleDefs

section OrthogonalityDefs

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- One-sided submodule orthogonality `E ⊥ U`: `e * u = 0` for all `e ∈ E` and `u ∈ U`. -/
def SubmoduleOrth (E U : Submodule K A) : Prop :=
  ∀ e ∈ E, ∀ u ∈ U, e * u = 0

theorem submoduleOrth_def (E U : Submodule K A) :
    SubmoduleOrth E U = (∀ e ∈ E, ∀ u ∈ U, e * u = 0) := by rfl

@[grind =] theorem submoduleOrth_iff (E U : Submodule K A) :
    SubmoduleOrth E U ↔ ∀ e ∈ E, ∀ u ∈ U, e * u = 0 := Iff.rfl

/-- `U` is an orthogonal complement of `E` in `A` (`E ⊥ U` and `A = E ⊕ U`). -/
def IsOrthogonalComplement (E U : Submodule K A) : Prop :=
  SubmoduleOrth E U ∧ IsCompl E U

theorem isOrthogonalComplement_def (E U : Submodule K A) :
    IsOrthogonalComplement E U = (SubmoduleOrth E U ∧ IsCompl E U) := by rfl

@[grind =] theorem isOrthogonalComplement_iff (E U : Submodule K A) :
    IsOrthogonalComplement E U ↔ SubmoduleOrth E U ∧ IsCompl E U := Iff.rfl

end OrthogonalityDefs

section ZeroMulAndProducts

/-- A minimal ideal contained in the annihilator of `A` has dimension `1`. -/
theorem finrank_eq_one_of_isMinimalIdeal_le_annihilator {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {I : Submodule K A} (hI : IsMinimalIdeal K I)
    (hann : I ≤ NonAssocAlgebra.annihilator K A) :
    Module.finrank K I = 1 := by
  rw [isMinimalIdeal_iff] at hI
  have hex : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; push Not at h
    exact hI.1 (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot K).mpr (h y hy))
  obtain ⟨x, hxI, hx0⟩ := hex
  have hspan_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K {x}) :=
    ⟨fun a y hy ↦ by
        have hyI : y ∈ I := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxI) hy
        rw [(NonAssocAlgebra.mem_annihilator_iff.mp (hann hyI) a).2]; exact Submodule.zero_mem _,
     fun y hy a ↦ by
        have hyI : y ∈ I := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxI) hy
        rw [(NonAssocAlgebra.mem_annihilator_iff.mp (hann hyI) a).1]; exact Submodule.zero_mem _⟩
  have hne : Submodule.span K {x} ≠ ⊥ := fun hbot ↦
    hx0 ((Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton x)))
  have hle : Submodule.span K {x} ≤ I :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxI)
  rw [← hI.2.2 _ hspan_id hne hle]
  exact finrank_span_singleton hx0

/-- A nonzero two-sided ideal with no proper nonzero subideals of itself and zero multiplication
on `I × I` has dimension `1`. -/
theorem finrank_eq_one_of_no_proper_ideals_of_mul_eq_zero {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {I : Submodule K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) (hIne : I ≠ ⊥)
    (hno : ∀ J : Submodule K (idealToSubalgebra hI),
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K J → J = ⊥ ∨ J = ⊤)
    (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) :
    Module.finrank K I = 1 := by
  have hex : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; push Not at h
    exact hIne (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot K).mpr (h y hy))
  obtain ⟨x, hxI, hx0⟩ := hex
  let x' : idealToSubalgebra hI := ⟨x, hxI⟩
  let J : Submodule K (idealToSubalgebra hI) := Submodule.span K {x'}
  have hJ_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J :=
    ⟨fun a y _ ↦ by
        have hmul0 : a * y = 0 := Subtype.ext (hmul a.1 a.2 y.1 y.2)
        rw [hmul0]; exact J.zero_mem,
     fun y _ a ↦ by
        have hmul0 : y * a = 0 := Subtype.ext (hmul y.1 y.2 a.1 a.2)
        rw [hmul0]; exact J.zero_mem⟩
  rcases hno J hJ_id with hbot | htop
  · exfalso
    have hx'0 : x' = 0 :=
      (Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton x'))
    exact hx0 (congrArg Subtype.val hx'0)
  · have h1 : Module.finrank K J = 1 :=
      finrank_span_singleton (fun h ↦ hx0 (congrArg Subtype.val h))
    have h2 : Module.finrank K (idealToSubalgebra hI) = 1 := by
      rw [← h1, htop, finrank_top]
    rw [← toSubmodule_idealToSubalgebra hI, (idealToSubalgebra hI).toSubmoduleEquiv.finrank_eq]
    exact h2

private lemma eq_bot_of_mul_eq_zero_of_isSimple {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (hS : NonAssocAlgebra.IsSimple K A)
    {x : A} (hx : ∀ a : A, a * x = 0 ∧ x * a = 0) : x = 0 := by
  have hann : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (NonAssocAlgebra.annihilator K A) :=
    ⟨fun a y hy ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun b ↦ by
        have h := (NonAssocAlgebra.mem_annihilator_iff.mp hy a).2
        simp [h],
     fun y hy a ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun b ↦ by
        have h := (NonAssocAlgebra.mem_annihilator_iff.mp hy a).1
        simp [h]⟩
  rcases hS.2 _ hann with hbot | htop
  · exact (Submodule.mem_bot K).mp (hbot ▸ NonAssocAlgebra.mem_annihilator_iff.mpr
      fun a ↦ ⟨(hx a).2, (hx a).1⟩)
  · obtain ⟨a, b, hab⟩ := hS.1
    exfalso; exact hab (NonAssocAlgebra.mem_annihilator_iff.mp
      (htop ▸ Submodule.mem_top : a ∈ NonAssocAlgebra.annihilator K A) b).1

private def fstProdEquiv (K A₁ A₂ : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A₁]
    [NonUnitalNonAssocSemiring A₂] [Module K A₁] [Module K A₂]
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K
      (Submodule.prod (⊤ : Submodule K A₁) (⊥ : Submodule K A₂))) :
    A₁ ≃ₙₐ[K] idealToSubalgebra hI where
  toFun a := ⟨(a, 0), Submodule.mem_top, rfl⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (x.2.2).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_zero 0).symm)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' r _ := Subtype.ext (Prod.ext rfl (smul_zero r).symm)

private def sndProdEquiv (K A₁ A₂ : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A₁]
    [NonUnitalNonAssocSemiring A₂] [Module K A₁] [Module K A₂]
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K
      (Submodule.prod (⊥ : Submodule K A₁) (⊤ : Submodule K A₂))) :
    A₂ ≃ₙₐ[K] idealToSubalgebra hI where
  toFun b := ⟨(0, b), rfl, Submodule.mem_top⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (x.2.1).symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (mul_zero 0).symm rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm rfl)
  map_smul' r _ := Subtype.ext (Prod.ext (smul_zero r).symm rfl)

/-- Direct product of two simple evolution algebras is evolution-minimal-ideally simple with
nonzero product in its minimal ideals. -/
theorem isEvolMinimalIdeallySimpleNonZeroMul_prod {K A₁ A₂ : Type*} [Field K]
    [NonUnitalNonAssocRing A₁] [NonUnitalNonAssocRing A₂] [Module K A₁] [Module K A₂]
    [IsScalarTower K A₁ A₁] [SMulCommClass K A₁ A₁]
    [IsScalarTower K A₂ A₂] [SMulCommClass K A₂ A₂]
    (hS₁ : NonAssocAlgebra.IsSimple K A₁) (hS₂ : NonAssocAlgebra.IsSimple K A₂)
    (hE₁ : EvolutionAlgebra.IsEvolutionAlgebra K A₁)
    (hE₂ : EvolutionAlgebra.IsEvolutionAlgebra K A₂) :
    IsEvolMinimalIdeallySimpleNonZeroMul K (A₁ × A₂) := by
  intro I hI
  rw [isMinimalIdeal_iff] at hI
  let I₁ : Submodule K A₁ :=
    { carrier := {x | (x, 0) ∈ I}
      add_mem' := fun hx hy ↦ by
        change (_ + _, 0) ∈ I
        simpa only [Prod.mk_add_mk, add_zero] using I.add_mem hx hy
      zero_mem' := by change (0, 0) ∈ I; exact I.zero_mem
      smul_mem' := fun r x hx ↦ by
        change (r • x, 0) ∈ I
        simpa only [Prod.smul_mk, smul_zero] using I.smul_mem r hx }
  let I₂ : Submodule K A₂ :=
    { carrier := {y | (0, y) ∈ I}
      add_mem' := fun hx hy ↦ by
        change (0, _ + _) ∈ I
        simpa only [Prod.mk_add_mk, add_zero] using I.add_mem hx hy
      zero_mem' := by change (0, 0) ∈ I; exact I.zero_mem
      smul_mem' := fun r y hy ↦ by
        change (0, r • y) ∈ I
        simpa only [Prod.smul_mk, smul_zero] using I.smul_mem r hy }
  have hI₁_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I₁ :=
    ⟨fun a x hx ↦ by
        change (a * x, 0) ∈ I
        simpa only [Prod.mul_def, mul_zero] using hI.2.1.1 (a, 0) (x, 0) hx,
     fun x hx a ↦ by
        change (x * a, 0) ∈ I
        simpa only [Prod.mul_def, mul_zero] using hI.2.1.2 (x, 0) hx (a, 0)⟩
  have hI₂_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I₂ :=
    ⟨fun a y hy ↦ by
        change (0, a * y) ∈ I
        simpa only [Prod.mul_def, mul_zero] using hI.2.1.1 (0, a) (0, y) hy,
     fun y hy a ↦ by
        change (0, y * a) ∈ I
        simpa only [Prod.mul_def, mul_zero] using hI.2.1.2 (0, y) hy (0, a)⟩
  have hP₁ : NonAssocAlgebra.IsTwoSidedIdealSubmodule K
      (Submodule.prod (⊤ : Submodule K A₁) (⊥ : Submodule K A₂)) :=
    ⟨fun a ⟨x₁, x₂⟩ hx ↦ ⟨Submodule.mem_top, by
        have hx2 : x₂ = 0 := (Submodule.mem_bot K).mp hx.2
        change a.2 * x₂ ∈ (⊥ : Submodule K A₂)
        rw [hx2, mul_zero]; exact Submodule.zero_mem _⟩,
     fun ⟨x₁, x₂⟩ hx a ↦ ⟨Submodule.mem_top, by
        have hx2 : x₂ = 0 := (Submodule.mem_bot K).mp hx.2
        change x₂ * a.2 ∈ (⊥ : Submodule K A₂)
        rw [hx2, zero_mul]; exact Submodule.zero_mem _⟩⟩
  have hP₂ : NonAssocAlgebra.IsTwoSidedIdealSubmodule K
      (Submodule.prod (⊥ : Submodule K A₁) (⊤ : Submodule K A₂)) :=
    ⟨fun a ⟨x₁, x₂⟩ hx ↦ ⟨by
        have hx1 : x₁ = 0 := (Submodule.mem_bot K).mp hx.1
        change a.1 * x₁ ∈ (⊥ : Submodule K A₁)
        rw [hx1, mul_zero]; exact Submodule.zero_mem _, Submodule.mem_top⟩,
     fun ⟨x₁, x₂⟩ hx a ↦ ⟨by
        have hx1 : x₁ = 0 := (Submodule.mem_bot K).mp hx.1
        change x₁ * a.1 ∈ (⊥ : Submodule K A₁)
        rw [hx1, zero_mul]; exact Submodule.zero_mem _, Submodule.mem_top⟩⟩
  rcases hS₁.2 I₁ hI₁_id with h1bot | h1top
  · rcases hS₂.2 I₂ hI₂_id with h2bot | h2top
    · exfalso; apply hI.1; rw [eq_bot_iff]; intro ⟨x, y⟩ hxy; rw [Submodule.mem_bot]
      have hx0 : x = 0 := eq_bot_of_mul_eq_zero_of_isSimple hS₁ fun a ↦
        ⟨(Submodule.mem_bot K).mp (h1bot ▸ show a * x ∈ I₁ from by
            change (a * x, 0) ∈ I
            simpa only [Prod.mul_def, zero_mul] using hI.2.1.1 (a, 0) (x, y) hxy),
         (Submodule.mem_bot K).mp (h1bot ▸ show x * a ∈ I₁ from by
            change (x * a, 0) ∈ I
            simpa only [Prod.mul_def, mul_zero] using hI.2.1.2 (x, y) hxy (a, 0))⟩
      have hy0 : y = 0 := eq_bot_of_mul_eq_zero_of_isSimple hS₂ fun b ↦
        ⟨(Submodule.mem_bot K).mp (h2bot ▸ show b * y ∈ I₂ from by
            change (0, b * y) ∈ I
            simpa only [Prod.mul_def, zero_mul] using hI.2.1.1 (0, b) (x, y) hxy),
         (Submodule.mem_bot K).mp (h2bot ▸ show y * b ∈ I₂ from by
            change (0, y * b) ∈ I
            simpa only [Prod.mul_def, mul_zero] using hI.2.1.2 (x, y) hxy (0, b))⟩
      exact Prod.ext hx0 hy0
    · have hle : Submodule.prod (⊥ : Submodule K A₁) (⊤ : Submodule K A₂) ≤ I := by
        rintro ⟨x, y⟩ ⟨hx, _⟩
        rw [SetLike.mem_coe, Submodule.mem_bot K] at hx; subst hx
        exact (h2top ▸ Submodule.mem_top : y ∈ I₂)
      have hne : Submodule.prod (⊥ : Submodule K A₁) (⊤ : Submodule K A₂) ≠ ⊥ := fun hbot ↦ by
        obtain ⟨a, b, hab⟩ := hS₂.1
        have hmem : (0, a * b) ∈ (⊥ : Submodule K (A₁ × A₂)) :=
          hbot ▸ ⟨rfl, Submodule.mem_top⟩
        rw [Submodule.mem_bot K] at hmem
        exact hab (congrArg Prod.snd hmem)
      have heq : Submodule.prod (⊥ : Submodule K A₁) (⊤ : Submodule K A₂) = I :=
        hI.2.2 _ hP₂ hne hle
      subst heq
      let e := sndProdEquiv K A₁ A₂ hP₂
      have hs : NonAssocAlgebra.IsSimple K (idealToSubalgebra hP₂) :=
        (NonAssocAlgebra.isSimple_congr e).mp hS₂
      exact ⟨⟨hP₂, hs, hs.1⟩, (isEvolutionIdeal_def K _).to_iff.mpr ⟨hP₂,
        (isEvolutionSubalgebra_iff K _).mpr ((EvolutionAlgebra.isEvolutionAlgebra_congr e).mp hE₂)⟩⟩
  · have hle : Submodule.prod (⊤ : Submodule K A₁) (⊥ : Submodule K A₂) ≤ I := by
      rintro ⟨x, y⟩ ⟨_, hy⟩
      rw [SetLike.mem_coe, Submodule.mem_bot K] at hy; subst hy
      exact (h1top ▸ Submodule.mem_top : x ∈ I₁)
    have hne : Submodule.prod (⊤ : Submodule K A₁) (⊥ : Submodule K A₂) ≠ ⊥ := fun hbot ↦ by
      obtain ⟨a, b, hab⟩ := hS₁.1
      have hmem : (a * b, 0) ∈ (⊥ : Submodule K (A₁ × A₂)) :=
        hbot ▸ ⟨Submodule.mem_top, rfl⟩
      rw [Submodule.mem_bot K] at hmem
      exact hab (congrArg Prod.fst hmem)
    have heq : Submodule.prod (⊤ : Submodule K A₁) (⊥ : Submodule K A₂) = I :=
      hI.2.2 _ hP₁ hne hle
    subst heq
    let e := fstProdEquiv K A₁ A₂ hP₁
    have hs : NonAssocAlgebra.IsSimple K (idealToSubalgebra hP₁) :=
      (NonAssocAlgebra.isSimple_congr e).mp hS₁
    exact ⟨⟨hP₁, hs, hs.1⟩, (isEvolutionIdeal_def K _).to_iff.mpr ⟨hP₁,
      (isEvolutionSubalgebra_iff K _).mpr ((EvolutionAlgebra.isEvolutionAlgebra_congr e).mp hE₁)⟩⟩

/-- An extension evolution ideal that is a minimal ideal with nonzero multiplication is a simple
ideal. -/
theorem isSimpleIdeal_of_isExtEvolutionIdeal {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {I : Submodule K A}
    (hmin : IsMinimalIdeal K I) (hext : IsExtEvolutionIdeal K I)
    (hmul : NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra hext.toIsTwoSidedIdealSubmodule)) :
    IsSimpleIdeal K A I := by
  have hid := hext.toIsTwoSidedIdealSubmodule
  rw [isExtEvolutionIdeal_def] at hext
  have hsl := (satisfiesSubsetLinearExt_iff_satisfiesIdealExt hid).mpr hext
  rw [satisfiesSubsetLinearExt_def] at hsl
  obtain ⟨T, hTI, hIspan, hT⟩ := hsl
  rw [extendsToNaturalBasis_def] at hT; obtain ⟨B, b, hb, hbval, hTB⟩ := hT
  refine ⟨hid, hmul, fun J hJ ↦ ?_⟩
  let J' : Submodule K A := J.map (idealToSubalgebra hid).toSubmodule.subtype
  have hJ'_le : J' ≤ I := by rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hJ'_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J' := by
    have hr : NonAssocAlgebra.IsRightIdealSubmodule K J' := by
      rintro x ⟨⟨x0, hx0⟩, hxJ, rfl⟩ a
      have ha_decomp : a = ∑ i ∈ (b.repr a).support, b.repr a i • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr a).symm
      rw [ha_decomp, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [mul_smul_comm]
      refine J'.smul_mem _ ?_
      by_cases hiT : i.1 ∈ T
      · let bi : idealToSubalgebra hid := ⟨b i, hTI (by rw [hbval i]; exact hiT)⟩
        exact ⟨⟨x0, hx0⟩ * bi, hJ.2 ⟨x0, hx0⟩ hxJ bi, rfl⟩
      · have hx0_span : x0 ∈ Submodule.span K T := hIspan hx0
        have hmul0 : x0 * b i = 0 := Submodule.span_induction (p := fun z _ ↦ z * b i = 0)
          (fun t ht ↦ by
            have hti : (⟨t, hTB ht⟩ : B) ≠ i := fun h ↦ hiT (by
              have hval : t = i.1 := congrArg Subtype.val h
              exact hval ▸ ht)
            simpa [hbval] using hb ⟨t, hTB ht⟩ i hti)
          (zero_mul _) (fun u v _ _ hu hv ↦ by rw [add_mul, hu, hv, add_zero])
          (fun r u _ hu ↦ by rw [smul_mul_assoc, hu, smul_zero]) hx0_span
        rw [show ((idealToSubalgebra hid).toSubmodule.subtype ⟨x0, hx0⟩ : A) * b i = x0 * b i
          from rfl, hmul0]
        exact J'.zero_mem
    exact ⟨fun a x hx ↦ hb.comm a x ▸ hr x hx a, hr⟩
  by_cases hJbot : J = ⊥
  · exact Or.inl hJbot
  · have hJ'ne : J' ≠ ⊥ := fun hbot ↦ hJbot <| eq_bot_iff.mpr fun ⟨y, hy⟩ hyJ ↦ by
      have hy0 : y = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨⟨y, hy⟩, hyJ, rfl⟩)
      exact (Submodule.mem_bot K).mpr (Subtype.ext hy0)
    have hJ'eq := (isMinimalIdeal_iff K I).mp hmin |>.2.2 J' hJ'_id hJ'ne hJ'_le
    refine Or.inr (eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ ?_)
    have hyJ' : y ∈ J' := hJ'eq.symm ▸ hy
    obtain ⟨⟨z, hz⟩, hzJ, hzy⟩ := hyJ'
    have hyz : (⟨y, hy⟩ : idealToSubalgebra hid) = ⟨z, hz⟩ := Subtype.ext hzy.symm
    exact hyz ▸ hzJ

/-- Discrepancy witness for Remark 78 (`main.tex` lines 1050–1052): on the `1`-dimensional
zero-product evolution algebra `A = OfMatrix (0 : Matrix (Fin 1) (Fin 1) K)`, `⊤` is a minimal
extension evolution ideal with orthogonal complement `⊥`, yet `⊤` is not simple because its
product is identically zero. -/
theorem isSimpleIdeal_of_isExtEvolutionIdeal_zero_witness (K : Type*) [Field K] :
    let A := EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) K)
    IsMinimalIdeal K (⊤ : Submodule K A) ∧
      IsExtEvolutionIdeal K (⊤ : Submodule K A) ∧
      IsOrthogonalComplement (⊥ : Submodule K A) ⊤ ∧
      ¬ IsSimpleIdeal K A (⊤ : Submodule K A) := by
  intro A
  let e₀ : A := EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) K) 0
  have he₀_ne : e₀ ≠ 0 := (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) K)).ne_zero 0
  have hmin : IsMinimalIdeal K (⊤ : Submodule K A) := by
    rw [isMinimalIdeal_iff]
    refine ⟨fun hbot ↦ he₀_ne ?_, NonAssocAlgebra.isTwoSidedIdealSubmodule_top K, ?_⟩
    · exact (Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top)
    · intro J _ hJne _
      refine eq_top_iff.mpr fun y _ ↦ ?_
      have hex : ∃ x ∈ J, x ≠ 0 := by
        by_contra h; push Not at h
        exact hJne (le_bot_iff.mp fun z hz ↦ (Submodule.mem_bot K).mpr (h z hz))
      obtain ⟨x, hxJ, hx0⟩ := hex
      have hx_0 : x 0 ≠ 0 := fun h0 ↦ hx0 (funext fun j ↦ by fin_cases j; exact h0)
      have he₀_eq : e₀ = (x 0)⁻¹ • x := funext fun j ↦ by
        fin_cases j
        change (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) K) 0) 0 = (x 0)⁻¹ * x 0
        rw [EvolutionAlgebra.stdBasis_apply]; simp [inv_mul_cancel₀ hx_0]
      have he₀_J : e₀ ∈ J := he₀_eq ▸ J.smul_mem (x 0)⁻¹ hxJ
      have hy_eq : y = y 0 • e₀ := funext fun j ↦ by
        fin_cases j
        change y 0 = y 0 * (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) K) 0) 0
        rw [EvolutionAlgebra.stdBasis_apply]; simp
      exact hy_eq ▸ J.smul_mem (y 0) he₀_J
  have hext : IsExtEvolutionIdeal K (⊤ : Submodule K A) :=
    isExtEvolutionIdeal_top (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix 0)
  have horth : IsOrthogonalComplement (⊥ : Submodule K A) ⊤ :=
    ⟨fun x hx _ _ ↦ by rw [(Submodule.mem_bot K).mp hx, zero_mul], isCompl_bot_top⟩
  have hnot : ¬ IsSimpleIdeal K A (⊤ : Submodule K A) := by
    rintro ⟨_, hS⟩
    obtain ⟨x, y, hxy⟩ := hS.1
    apply hxy
    apply Subtype.ext
    funext j
    fin_cases j
    change ((x : A) * (y : A)) 0 = (0 : A) 0
    rw [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_zero_apply]
    simp
  exact ⟨hmin, hext, horth, hnot⟩

/-- Repaired Remark L1050 (Part 2, algebra simplicity): a minimal ideal `I` with nonzero internal
multiplication and a two-sided orthogonal complement `E` (`E ⊥ I`, `I ⊥ E`, `IsCompl I E`) is
simple as a non-unital `K`-algebra. -/
theorem isSimple_idealToSubalgebra_of_isMinimalIdeal_of_twoSidedOrth {K A : Type*}
    [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] {I E : Submodule K A}
    (hmin : IsMinimalIdeal K I) (hid : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    (hmul : NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra hid))
    (horthE : SubmoduleOrth E I) (horthI : SubmoduleOrth I E) (hcompl : IsCompl I E) :
    NonAssocAlgebra.IsSimple K (idealToSubalgebra hid) := by
  refine ⟨hmul, fun J hJ ↦ ?_⟩
  let J' : Submodule K A := J.map (idealToSubalgebra hid).toSubmodule.subtype
  have hJ'_le : J' ≤ I := by rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hJ'_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J' := by
    refine ⟨fun x y hy ↦ ?_, fun y hy x ↦ ?_⟩
    · obtain ⟨⟨y₀, hy₀⟩, hyJ, rfl⟩ := hy
      obtain ⟨u, huI, v, hvE, rfl⟩ := Submodule.mem_sup.mp
        (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ I ⊔ E)
      have hmul_eq : (u + v) * y₀ = u * y₀ := by
        rw [add_mul, horthE v hvE y₀ hy₀, add_zero]
      change (u + v) * y₀ ∈ J'
      rw [hmul_eq]
      exact ⟨(⟨u, huI⟩ : idealToSubalgebra hid) * ⟨y₀, hy₀⟩,
        hJ.1 ⟨u, huI⟩ ⟨y₀, hy₀⟩ hyJ, rfl⟩
    · obtain ⟨⟨y₀, hy₀⟩, hyJ, rfl⟩ := hy
      obtain ⟨u, huI, v, hvE, rfl⟩ := Submodule.mem_sup.mp
        (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ I ⊔ E)
      have hmul_eq : y₀ * (u + v) = y₀ * u := by
        rw [mul_add, horthI y₀ hy₀ v hvE, add_zero]
      change y₀ * (u + v) ∈ J'
      rw [hmul_eq]
      exact ⟨(⟨y₀, hy₀⟩ : idealToSubalgebra hid) * ⟨u, huI⟩,
        hJ.2 ⟨y₀, hy₀⟩ hyJ ⟨u, huI⟩, rfl⟩
  by_cases hJbot : J = ⊥
  · exact Or.inl hJbot
  · have hJ'ne : J' ≠ ⊥ := fun hbot ↦ hJbot <| eq_bot_iff.mpr fun ⟨y, hy⟩ hyJ ↦ by
      have hy0 : y = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨⟨y, hy⟩, hyJ, rfl⟩)
      exact (Submodule.mem_bot K).mpr (Subtype.ext hy0)
    have hJ'eq : J' = I := (isMinimalIdeal_iff K I).mp hmin |>.2.2 J' hJ'_id hJ'ne hJ'_le
    refine Or.inr (eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ ?_)
    have hyJ' : y ∈ J' := hJ'eq.symm ▸ hy
    obtain ⟨⟨z, hz⟩, hzJ, hzy⟩ := hyJ'
    exact (show (⟨y, hy⟩ : idealToSubalgebra hid) = ⟨z, hz⟩ from Subtype.ext hzy.symm) ▸ hzJ

/-- Repaired Remark L1050 (Part 2): a minimal ideal `I` with nonzero internal multiplication and a
two-sided orthogonal complement `E` (`E ⊥ I`, `I ⊥ E`, `IsCompl I E`) is a simple ideal of `A`. -/
theorem isSimpleIdeal_of_isMinimalIdeal_of_twoSidedOrth {K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] {I E : Submodule K A}
    (hmin : IsMinimalIdeal K I)
    (hmul : NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra ((isMinimalIdeal_iff K I).mp hmin).2.1))
    (horthE : SubmoduleOrth E I) (horthI : SubmoduleOrth I E) (hcompl : IsCompl I E) :
    IsSimpleIdeal K A I :=
  let hid := ((isMinimalIdeal_iff K I).mp hmin).2.1
  ⟨hid, isSimple_idealToSubalgebra_of_isMinimalIdeal_of_twoSidedOrth
    hmin hid hmul horthE horthI hcompl⟩

/-- Matrix for the 4D evolution algebra with 2D minimal evolution ideal `span {e₀ + e₁, e₂ + e₃}`
that is not simple (`span {e₀ + e₁ + e₂ + e₃}` is a proper nonzero ideal of `I`). -/
def ex1056Matrix (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 2 ∨ j = 3 then -1 else 0)
    else if i = 1 then (if j = 0 ∨ j = 1 then -1 else 0)
    else if i = 2 then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 2 ∨ j = 3 then 1 else 0)

@[simp] theorem ex1056Matrix_apply {K : Type*} [Field K] (i j : Fin 4) :
    ex1056Matrix K i j =
      if i = 0 then (if j = 2 ∨ j = 3 then -1 else 0)
      else if i = 1 then (if j = 0 ∨ j = 1 then -1 else 0)
      else if i = 2 then (if j = 0 ∨ j = 1 then 1 else 0)
      else (if j = 2 ∨ j = 3 then 1 else 0) := by rfl

/-- The 2D ideal `span {e₀ + e₁, e₂ + e₃}` inside `EvolutionAlgebra.OfMatrix (ex1056Matrix K)`. -/
noncomputable def ex1056Ideal (K : Type*) [Field K] :
    Submodule K (EvolutionAlgebra.OfMatrix (ex1056Matrix K)) :=
  Submodule.span K {EvolutionAlgebra.stdBasis (ex1056Matrix K) 0 +
      EvolutionAlgebra.stdBasis (ex1056Matrix K) 1,
    EvolutionAlgebra.stdBasis (ex1056Matrix K) 2 +
      EvolutionAlgebra.stdBasis (ex1056Matrix K) 3}

private lemma ex1056_mul_basis {K : Type*} [Field K] :
    let ω := ex1056Matrix K
    let e := EvolutionAlgebra.stdBasis ω
    let u := e 0 + e 1
    let v := e 2 + e 3
    e 0 * e 0 = -v ∧ e 1 * e 1 = -u ∧ e 2 * e 2 = u ∧ e 3 * e 3 = v := by
  intro ω e u v
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k; dsimp only [e, v, ω]; rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases k <;> simp [EvolutionAlgebra.ofMatrix_neg_apply, EvolutionAlgebra.ofMatrix_add_apply]
  · funext k; dsimp only [e, u, ω]; rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases k <;> simp [EvolutionAlgebra.ofMatrix_neg_apply, EvolutionAlgebra.ofMatrix_add_apply]
  · funext k; dsimp only [e, u, ω]; rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases k <;> simp [EvolutionAlgebra.ofMatrix_add_apply]
  · funext k; dsimp only [e, v, ω]; rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases k <;> simp [EvolutionAlgebra.ofMatrix_add_apply]

theorem isMinimalEvolutionIdeal_ex1056Ideal (K : Type*) [Field K] :
    IsMinimalIdeal K (ex1056Ideal K) ∧ IsMinimalEvolutionIdeal K (ex1056Ideal K) ∧
      Module.finrank K (ex1056Ideal K) = 2 := by
  classical
  let ω := ex1056Matrix K
  let e := EvolutionAlgebra.stdBasis ω
  let u := e 0 + e 1
  let v := e 2 + e 3
  obtain ⟨h00, h11, h22, h33⟩ := ex1056_mul_basis (K := K)
  have hu_mem : u ∈ ex1056Ideal K := Submodule.subset_span (Set.mem_insert u _)
  have hv_mem : v ∈ ex1056Ideal K := Submodule.subset_span (Set.mem_insert_of_mem u rfl)
  have hmul_tab : e 0 * u = -v ∧ e 1 * u = -u ∧ e 2 * u = 0 ∧ e 3 * u = 0 ∧
      e 0 * v = 0 ∧ e 1 * v = 0 ∧ e 2 * v = u ∧ e 3 * v = v := by
    have ho : ∀ i j : Fin 4, i ≠ j → e i * e j = 0 := fun i j hij ↦
      EvolutionAlgebra.isNaturalBasis_stdBasis ω i j hij
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show u = e 0 + e 1 from rfl, mul_add, h00, ho 0 1 (by decide), add_zero]
    · rw [show u = e 0 + e 1 from rfl, mul_add, ho 1 0 (by decide), h11, zero_add]
    · rw [show u = e 0 + e 1 from rfl, mul_add, ho 2 0 (by decide), ho 2 1 (by decide), add_zero]
    · rw [show u = e 0 + e 1 from rfl, mul_add, ho 3 0 (by decide), ho 3 1 (by decide), add_zero]
    · rw [show v = e 2 + e 3 from rfl, mul_add, ho 0 2 (by decide), ho 0 3 (by decide), add_zero]
    · rw [show v = e 2 + e 3 from rfl, mul_add, ho 1 2 (by decide), ho 1 3 (by decide), add_zero]
    · rw [show v = e 2 + e 3 from rfl, mul_add, h22, ho 2 3 (by decide), add_zero]
    · rw [show v = e 2 + e 3 from rfl, mul_add, ho 3 2 (by decide), h33, zero_add]
  have hid : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (ex1056Ideal K) := by
    have hr : NonAssocAlgebra.IsRightIdealSubmodule K (ex1056Ideal K) := by
      intro x hx a
      have ha : a = a 0 • e 0 + a 1 • e 1 + a 2 • e 2 + a 3 • e 3 := funext fun k ↦ by
        fin_cases k <;> simp [e, EvolutionAlgebra.ofMatrix_add_apply,
          EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply]
      have hu_mul : ∀ i : Fin 4, u * e i ∈ ex1056Ideal K := fun i ↦ by
        rw [mul_comm]; fin_cases i
        · change e 0 * u ∈ _; rw [hmul_tab.1]; exact Submodule.neg_mem _ hv_mem
        · change e 1 * u ∈ _; rw [hmul_tab.2.1]; exact Submodule.neg_mem _ hu_mem
        · change e 2 * u ∈ _; rw [hmul_tab.2.2.1]; exact Submodule.zero_mem _
        · change e 3 * u ∈ _; rw [hmul_tab.2.2.2.1]; exact Submodule.zero_mem _
      have hv_mul : ∀ i : Fin 4, v * e i ∈ ex1056Ideal K := fun i ↦ by
        rw [mul_comm]; fin_cases i
        · change e 0 * v ∈ _; rw [hmul_tab.2.2.2.2.1]; exact Submodule.zero_mem _
        · change e 1 * v ∈ _; rw [hmul_tab.2.2.2.2.2.1]; exact Submodule.zero_mem _
        · change e 2 * v ∈ _; rw [hmul_tab.2.2.2.2.2.2.1]; exact hu_mem
        · change e 3 * v ∈ _; rw [hmul_tab.2.2.2.2.2.2.2]; exact hv_mem
      refine Submodule.span_induction (p := fun y _ ↦ y * a ∈ ex1056Ideal K)
        (by
          rintro z (rfl | rfl)
          · rw [ha, mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
              mul_smul_comm]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.add_mem _ (Submodule.smul_mem _ _ (hu_mul 0))
                (Submodule.smul_mem _ _ (hu_mul 1)))
              (Submodule.smul_mem _ _ (hu_mul 2))) (Submodule.smul_mem _ _ (hu_mul 3))
          · rw [ha, mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
              mul_smul_comm]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.add_mem _ (Submodule.smul_mem _ _ (hv_mul 0))
                (Submodule.smul_mem _ _ (hv_mul 1)))
              (Submodule.smul_mem _ _ (hv_mul 2))) (Submodule.smul_mem _ _ (hv_mul 3)))
        (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
        (fun r x₁ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁) hx
    exact ⟨fun a x hx ↦ mul_comm a x ▸ hr x hx a, hr⟩
  have huv_li : LinearIndependent K ![u, v] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      u, v, e, EvolutionAlgebra.ofMatrix_sum_apply, EvolutionAlgebra.ofMatrix_add_apply,
      EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  have hmin : IsMinimalIdeal K (ex1056Ideal K) := by
    rw [isMinimalIdeal_iff]
    refine ⟨fun hbot ↦ ?_, hid, fun J hJ hJne hJI ↦ le_antisymm hJI ?_⟩
    · have hu0 : u = 0 := (Submodule.mem_bot K).mp (hbot ▸ hu_mem)
      have h0 := congrFun hu0 0
      simp [u, e, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
        EvolutionAlgebra.ofMatrix_zero_apply] at h0
    · have hex : ∃ w ∈ J, w ≠ 0 := by
        by_contra h; push Not at h
        exact hJne (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot K).mpr (h y hy))
      obtain ⟨w, hwJ, hw0⟩ := hex
      have hw_mem : w ∈ ex1056Ideal K := hJI hwJ
      obtain ⟨a, b, hab⟩ : ∃ a b : K, w = a • u + b • v := by
        rcases Submodule.mem_span_insert.mp hw_mem with ⟨a, y, hy, rfl⟩
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨a, b, rfl⟩
      have huv_in_J : u ∈ J ∧ v ∈ J := by
        by_cases ha0 : a = 0
        · have hb0 : b ≠ 0 := fun hb ↦ hw0 (by simp [hab, ha0, hb])
          have hvJ : v ∈ J := by
            have hm := hJ.1 (e 3) _ hwJ
            have heq : e 3 * w = b • v := by
              rw [hab, ha0, zero_smul, zero_add, mul_smul_comm, hmul_tab.2.2.2.2.2.2.2]
            rw [heq] at hm
            have hm' := J.smul_mem b⁻¹ hm
            rwa [smul_smul, inv_mul_cancel₀ hb0, one_smul] at hm'
          have huJ : u ∈ J := by
            have hm := hJ.1 (e 2) _ hvJ; rwa [hmul_tab.2.2.2.2.2.2.1] at hm
          exact ⟨huJ, hvJ⟩
        · have hvJ : v ∈ J := by
            have hm := hJ.1 (e 0) _ hwJ
            have heq : e 0 * w = -(a • v) := by
              rw [hab, mul_add, mul_smul_comm, mul_smul_comm, hmul_tab.1, hmul_tab.2.2.2.2.1,
                smul_zero, add_zero, smul_neg]
            rw [heq] at hm
            have hm' := J.smul_mem (-a⁻¹) hm
            rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ha0, one_smul] at hm'
          have huJ : u ∈ J := by
            have hm := hJ.1 (e 2) _ hvJ; rwa [hmul_tab.2.2.2.2.2.2.1] at hm
          exact ⟨huJ, hvJ⟩
      exact Submodule.span_le.mpr (by rintro y (rfl | rfl); exacts [huv_in_J.1, huv_in_J.2])
  have hev : IsEvolutionIdeal K (ex1056Ideal K) := by
    rw [isEvolutionIdeal_def]
    refine ⟨hid, ?_⟩
    let buv : Fin 2 → idealToSubalgebra hid := ![⟨u, hu_mem⟩, ⟨v, hv_mem⟩]
    have hli : LinearIndependent K buv :=
      LinearIndependent.of_comp (idealToSubalgebra hid).toSubmodule.subtype <| by
        have hcomp : ((idealToSubalgebra hid).toSubmodule.subtype ∘ buv) = ![u, v] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [hcomp]; exact huv_li
    have hsp : ⊤ ≤ Submodule.span K (Set.range buv) := by
      rintro ⟨x, hx⟩ _
      rcases Submodule.mem_span_insert.mp hx with ⟨a, y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [show (⟨a • u + b • v, hx⟩ : idealToSubalgebra hid) = a • buv 0 + b • buv 1 from
        Subtype.ext rfl]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [isEvolutionSubalgebra_iff]
    refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp)
      fun i j hij ↦ Subtype.ext ?_
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    have ho : ∀ p q : Fin 4, p ≠ q → e p * e q = 0 := fun p q hpq ↦
      EvolutionAlgebra.isNaturalBasis_stdBasis ω p q hpq
    fin_cases i <;> fin_cases j <;> dsimp only at hij
    · exact absurd rfl hij
    · change u * v = 0
      dsimp only [u, v]
      rw [add_mul, mul_add, mul_add, ho 0 2 (by decide), ho 0 3 (by decide),
        ho 1 2 (by decide), ho 1 3 (by decide)]; simp
    · change v * u = 0
      dsimp only [u, v]
      rw [add_mul, mul_add, mul_add, ho 2 0 (by decide), ho 2 1 (by decide),
        ho 3 0 (by decide), ho 3 1 (by decide)]; simp
    · exact absurd rfl hij
  have hdim : Module.finrank K (ex1056Ideal K) = 2 := by
    let buv : Fin 2 → ex1056Ideal K := ![⟨u, hu_mem⟩, ⟨v, hv_mem⟩]
    have hli : LinearIndependent K buv :=
      LinearIndependent.of_comp (ex1056Ideal K).subtype <| by
        have hcomp : ((ex1056Ideal K).subtype ∘ buv) = ![u, v] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [hcomp]; exact huv_li
    have hsp : ⊤ ≤ Submodule.span K (Set.range buv) := by
      rintro ⟨x, hx⟩ _
      rcases Submodule.mem_span_insert.mp hx with ⟨a, y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [show (⟨a • u + b • v, hx⟩ : ex1056Ideal K) = a • buv 0 + b • buv 1 from Subtype.ext rfl]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  exact ⟨hmin, isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal hmin hev, hdim⟩

/-- The 2D minimal evolution ideal `ex1056Ideal K` is NOT simple as an algebra, because
`span {e₀ + e₁ + e₂ + e₃}` is a proper nonzero ideal inside it. -/
theorem not_isSimpleIdeal_ex1056Ideal (K : Type*) [Field K] :
    ¬ IsSimpleIdeal K (EvolutionAlgebra.OfMatrix (ex1056Matrix K)) (ex1056Ideal K) := by
  rintro ⟨hid, _, hsimple⟩
  let ω := ex1056Matrix K
  let e := EvolutionAlgebra.stdBasis ω
  let u := e 0 + e 1
  let v := e 2 + e 3
  obtain ⟨h00, h11, h22, h33⟩ := ex1056_mul_basis (K := K)
  have ho : ∀ i j : Fin 4, i ≠ j → e i * e j = 0 := fun i j hij ↦
    EvolutionAlgebra.isNaturalBasis_stdBasis ω i j hij
  have huu : u * u = -(u + v) := by
    calc (e 0 + e 1) * (e 0 + e 1) = e 0 * e 0 + e 0 * e 1 + (e 1 * e 0 + e 1 * e 1) := by
          rw [add_mul, mul_add, mul_add]
      _ = -v + 0 + (0 + -u) := by
          rw [h00, h11, ho 0 1 (by decide), ho 1 0 (by decide)]
      _ = -(u + v) := by abel
  have hvv : v * v = u + v := by
    calc (e 2 + e 3) * (e 2 + e 3) = e 2 * e 2 + e 2 * e 3 + (e 3 * e 2 + e 3 * e 3) := by
          rw [add_mul, mul_add, mul_add]
      _ = u + 0 + (0 + v) := by
          rw [h22, h33, ho 2 3 (by decide), ho 3 2 (by decide)]
      _ = u + v := by abel
  have huv : u * v = 0 := by
    dsimp only [u, v]
    rw [add_mul, mul_add, mul_add, ho 0 2 (by decide), ho 0 3 (by decide),
      ho 1 2 (by decide), ho 1 3 (by decide)]; simp
  have hvu : v * u = 0 := mul_comm v u ▸ huv
  let w : idealToSubalgebra hid :=
    ⟨u + v, Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert u _))
      (Submodule.subset_span (Set.mem_insert_of_mem u rfl))⟩
  let J : Submodule K (idealToSubalgebra hid) := Submodule.span K {w}
  have hJ_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J := by
    have hr : NonAssocAlgebra.IsRightIdealSubmodule K J := by
      rintro x hx ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rcases Submodule.mem_span_insert.mp hy with ⟨a, z, hz, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hmul : (u + v) * (a • u + b • v) = (b - a) • (u + v) := by
        simp only [mul_add, mul_smul_comm, add_mul, huu, hvv, huv, hvu, add_zero, zero_add,
          smul_neg, sub_smul]
        abel
      have hsub : (r • w) * ⟨a • u + b • v, hy⟩ = (r * (b - a)) • w := Subtype.ext <| by
        simpa [w, smul_mul_assoc, smul_smul] using congrArg (r • ·) hmul
      rw [hsub]; exact J.smul_mem _ (Submodule.subset_span rfl)
    exact ⟨fun a x hx ↦ mul_comm a x ▸ hr x hx a, hr⟩
  rcases hsimple J hJ_id with hbot | htop
  · have hw0 : (w : EvolutionAlgebra.OfMatrix ω) = 0 :=
      congrArg Subtype.val ((Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span rfl))
    have h0 := congrFun hw0 0
    simp [w, u, v, e, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at h0
  · let u' : idealToSubalgebra hid := ⟨u, Submodule.subset_span (Set.mem_insert u _)⟩
    have huJ : u' ∈ J := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp huJ
    have hu_eq : u = r • (u + v) := congrArg Subtype.val hr.symm
    have h0 := congrFun hu_eq 0
    have h2 := congrFun hu_eq 2
    simp only [u, v, e, EvolutionAlgebra.ofMatrix_add_apply,
      EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply] at h0 h2
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_one] at h0 h2
    exact one_ne_zero (h0.trans h2.symm)

end ZeroMulAndProducts

section Theorem80

/-- Every `m`-dimensional simple evolution algebra over `K` admits a nonzero idempotent. -/
def SimpleEvolHasIdemp (m : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ ω : Matrix (Fin m) (Fin m) K,
    NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix ω) →
    ∃ e : EvolutionAlgebra.OfMatrix ω, NonAssocAlgebra.IsNonzeroIdempotent e

theorem simpleEvolHasIdemp_def (m : ℕ) (K : Type*) [Field K] :
    SimpleEvolHasIdemp m K =
      (∀ ω : Matrix (Fin m) (Fin m) K,
        NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix ω) →
        ∃ e : EvolutionAlgebra.OfMatrix ω, NonAssocAlgebra.IsNonzeroIdempotent e) := by rfl

@[grind =] theorem simpleEvolHasIdemp_iff (m : ℕ) (K : Type*) [Field K] :
    SimpleEvolHasIdemp m K ↔
      ∀ ω : Matrix (Fin m) (Fin m) K,
        NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix ω) →
        ∃ e : EvolutionAlgebra.OfMatrix ω, NonAssocAlgebra.IsNonzeroIdempotent e := Iff.rfl

theorem simpleEvolHasIdemp_one (K : Type*) [Field K] : SimpleEvolHasIdemp 1 K := by
  intro ω hS
  have hω0 : ω 0 0 ≠ 0 := by
    intro h0; obtain ⟨x, y, hxy⟩ := hS.1; apply hxy; funext k; fin_cases k
    simp [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_zero_apply, h0]
  let e : EvolutionAlgebra.OfMatrix ω := (ω 0 0)⁻¹ • EvolutionAlgebra.stdBasis ω 0
  refine ⟨e, fun h ↦ ?_, funext fun k ↦ ?_⟩
  · have h0 := congrFun h 0
    simp only [e, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
      ↓reduceIte, mul_one, EvolutionAlgebra.ofMatrix_zero_apply] at h0
    exact hω0 (inv_eq_zero.mp h0)
  · fin_cases k
    simp [e, EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_smul_apply,
      EvolutionAlgebra.stdBasis_apply]
    field_simp [hω0]

theorem simpleEvolHasIdemp_of_isRealClosed (m : ℕ) (R : Type*) [Field R] [IsRealClosed R] :
    SimpleEvolHasIdemp m R := fun ω hS ↦
  have : Module.Finite R (EvolutionAlgebra.OfMatrix ω) :=
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis ω)
  let ⟨e, he, _⟩ := exists_isNonzeroIdempotent_simple_of_isRealClosed
    (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix ω) hS
  ⟨e, he⟩

theorem simpleEvolHasIdemp_of_isAlgClosed (m : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    SimpleEvolHasIdemp m K := fun ω hS ↦
  have : Module.Finite K (EvolutionAlgebra.OfMatrix ω) :=
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis ω)
  let ⟨e, he, _⟩ := exists_isNonzeroIdempotent_simple_of_isAlgClosed
    (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix ω) hS
  ⟨e, he⟩

/-- Any finite-dimensional evolution algebra of dimension `m` over `K` is algebra-isomorphic to
`EvolutionAlgebra.OfMatrix ω` for its structure matrix `ω : Matrix (Fin m) (Fin m) K`. -/
theorem exists_equiv_ofMatrix_of_isEvolutionAlgebra {K B : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [FiniteDimensional K B] (hB : EvolutionAlgebra.IsEvolutionAlgebra K B) :
    ∃ ω : Matrix (Fin (Module.finrank K B)) (Fin (Module.finrank K B)) K,
      Nonempty (B ≃ₙₐ[K] EvolutionAlgebra.OfMatrix ω) := by
  classical
  rcases hB with ⟨s, b, hb⟩
  have hfin : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank K B := (Module.finrank_eq_card_basis b).symm
  let eqv : Fin (Module.finrank K B) ≃ s :=
    (Fin.castOrderIso hcard).symm.toEquiv.trans (Fintype.equivFin s).symm
  let b' : Module.Basis (Fin (Module.finrank K B)) K B := b.reindex eqv.symm
  have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun i j hij ↦ by
    simp only [b', Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb (eqv i) (eqv j) (fun h ↦ hij (eqv.injective h))
  exact ⟨EvolutionAlgebra.structureMatrix b', ⟨EvolutionAlgebra.equivOfMatrix b' hb'⟩⟩

/-- Every minimal ideal of an evolution-minimal-ideally simple algebra over a field in which
simple `m`-dimensional evolution algebras admit nonzero idempotents is generated by an
idempotent. -/
theorem hasMinIdGenByIdemp_of_simpleEvolHasIdemp {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : IsEvolMinimalIdeallySimpleNonZeroMul K A)
    (hhas : ∀ m : ℕ, 0 < m → m ≤ Module.finrank K A → SimpleEvolHasIdemp m K) :
    HasMinIdGenByIdemp K A := by
  rw [hasMinIdGenByIdemp_iff]
  intro I hI
  obtain ⟨⟨hid, hS, hmul⟩, hevI⟩ := hA I hI
  have hev := (isEvolutionSubalgebra_iff K _).mp hevI.isEvolutionSubalgebra
  let eI : ↥I ≃ₗ[K] ↥(idealToSubalgebra hid) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional K (idealToSubalgebra hid) := eI.finiteDimensional
  obtain ⟨ω, ⟨e⟩⟩ := exists_equiv_ofMatrix_of_isEvolutionAlgebra hev
  have hS_mat : NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix ω) :=
    (NonAssocAlgebra.isSimple_congr e).mp hS
  have hm_pos : 0 < Module.finrank K (idealToSubalgebra hid) := by
    by_contra h0
    have h0' : Module.finrank K (idealToSubalgebra hid) = 0 := by omega
    have hsub : Subsingleton (idealToSubalgebra hid) := Module.finrank_zero_iff.mp h0'
    obtain ⟨x, y, hxy⟩ := hmul
    exact hxy (by rw [Subsingleton.elim x 0, zero_mul])
  have hm_le : Module.finrank K (idealToSubalgebra hid) ≤ Module.finrank K A := by
    rw [← eI.finrank_eq]
    exact Submodule.finrank_le I
  obtain ⟨u, hu_ne, hu_idem⟩ := hhas _ hm_pos hm_le ω hS_mat
  let e₀ : A := (e.symm u).1
  have he₀_mem : e₀ ∈ I := (e.symm u).2
  have he₀_ne : e₀ ≠ 0 := fun h ↦ hu_ne <| by
    have : e.symm u = 0 := Subtype.ext h
    simpa using congrArg e this
  have he₀_sq : e₀ * e₀ = e₀ := congrArg Subtype.val (map_mul e.symm u u ▸
    congrArg e.symm hu_idem)
  exact ⟨e₀, he₀_mem, he₀_sq, tidSpan_singleton_eq_of_isMinimalIdeal hI he₀_mem he₀_ne⟩

/-- Every minimal ideal of an evolution-minimal-ideally simple algebra over a field whose
dimensions are `m`-FSEANI is generated by an idempotent. -/
theorem hasMinIdGenByIdemp_of_isFSEANI {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : IsEvolMinimalIdeallySimpleNonZeroMul K A)
    (hfseani : ∀ m : ℕ, 0 < m → m ≤ Module.finrank K A → IsFSEANI m K) :
    HasMinIdGenByIdemp K A :=
  hasMinIdGenByIdemp_of_simpleEvolHasIdemp hA fun m hm hle ω hS ↦ by
    have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix ω) := by
      have h := isNonTrivialZeroAxis_of_isSimple hS
        (EvolutionAlgebra.stdBasis ω) (EvolutionAlgebra.isNaturalBasis_stdBasis ω)
      rwa [EvolutionAlgebra.structureMatrix_stdBasis] at h
    exact (isNnidempMatrix_iff_exists_isNonzeroIdempotent ω).mp
      ((isFSEANI_iff m K).mp (hfseani m hm hle) ω hnt)

theorem hasMinIdGenByIdemp_of_isRealClosed {R A : Type*} [Field R] [IsRealClosed R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [FiniteDimensional R A] (hA : IsEvolMinimalIdeallySimpleNonZeroMul R A) :
    HasMinIdGenByIdemp R A :=
  hasMinIdGenByIdemp_of_simpleEvolHasIdemp hA fun m _ _ ↦ simpleEvolHasIdemp_of_isRealClosed m R

theorem hasMinIdGenByIdemp_of_isAlgClosed {K A : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : IsEvolMinimalIdeallySimpleNonZeroMul K A) :
    HasMinIdGenByIdemp K A :=
  hasMinIdGenByIdemp_of_simpleEvolHasIdemp hA fun m _ _ ↦ simpleEvolHasIdemp_of_isAlgClosed m K

end Theorem80

end SimpleIdeals

end Papers.arxiv_2505_01444
