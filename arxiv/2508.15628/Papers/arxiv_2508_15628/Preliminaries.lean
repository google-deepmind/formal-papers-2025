module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.Graded
public import PaperLib.Algebra.Superalgebra.AutomorphismDuality
public import PaperLib.Algebra.Superalgebra.Involution
import Mathlib.Data.PNat.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Preliminaries on Grassmann Algebras, $\mathbb{Z}_2$-Gradings, and $T_2$-Ideals

This module formalizes the standing Grassmann algebra setup from Section 1 and the definitions,
examples, universal properties, and graded polynomial identity foundations from Section 2.1 of
Alan Guimarães, *Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann
algebra: a survey* (`arXiv:2508.15628`).

1. **Standing Grassmann algebra setup (Section 1)**: over any field `F`, equivalence between
   `ringChar F ≠ 2` and `(2 : F) ≠ 0` together with `Invertible (2 : F)`; for an `F`-vector space
   `L` equipped with a `ℕ+`-indexed basis `b : Module.Basis ℕ+ F L`, the generators
   `grassmannGen b i` ($e_i$), initial ordered products `orderedGenProd b m` ($e_1 \cdots e_m$),
   and sorted exterior monomial basis `monomialBasis b s` ($B_E$).
2. **$\mathbb{Z}_2$-graded subspaces, subalgebras, ideals, and canonical examples (Section 2.1)**:
   `IsHomogeneousDeg`, `IsZ2GradedSubmodule`, `IsZ2GradedSubalgebra`, and `IsZ2GradedIdeal` with
   even-odd intersection splitting characterizations; the trivial $\mathbb{Z}_2$-grading
   `trivialZ2Grading`; the $2 \times 2$ matrix checkerboard grading `matrixTwoZ2Grading` with
   explicit diagonal and off-diagonal matrix-unit span formulas; and the canonical Grassmann
   grading `canonicalGrassmannGrading` ($E_{\mathrm{can}}$) with even-length and odd-length
   monomial span characterizations and component multiplication rules.
3. **Free superalgebra $F\langle Y \cup Z \rangle$, $\mathbb{Z}_2$-graded identities, and
   $T_2$-ideals (Section 2.1)**: `FreeSuperalgebra F` (`FreeAlgebra F (ℕ ⊕ ℕ)`) with the internal
   `ZMod 2`-grading `freeSuperGrading F` counting `Z`-variables modulo `2`, even and odd monomial
   span descriptions, universal lifting `freeSuperLift` to unique `GradedAlgHom`s, graded
   polynomial identity satisfaction `IsZ2GradedIdentity`, the $T_2$-ideal `t2Ideal 𝒜` ($T_2(A)$),
   `IsT2Ideal`, `t2IdealSpan` ($\langle S \rangle_{T_2}$), homogeneity, endomorphism invariance,
   and `GradedAlgEquiv` invariance.

## Main declarations

- `Papers.arxiv_2508_15628.ringChar_ne_two_iff_two_ne_zero`,
  `Papers.arxiv_2508_15628.invertibleTwoOfCharNeTwo`: characteristic-not-two equivalence and
  invertibility of `2` in a field.
- `Papers.arxiv_2508_15628.grassmannGen`, `Papers.arxiv_2508_15628.grassmannGen_mul_add`,
  `Papers.arxiv_2508_15628.grassmannGen_mul_eq_neg_mul`,
  `Papers.arxiv_2508_15628.grassmannGen_sq_eq_zero`: Grassmann generators $e_i$ and
  anticommutation relations.
- `Papers.arxiv_2508_15628.orderedGenFinset`, `Papers.arxiv_2508_15628.orderedGenProd`,
  `Papers.arxiv_2508_15628.orderedGenProd_zero`,
  `Papers.arxiv_2508_15628.orderedGenProd_succ`,
  `Papers.arxiv_2508_15628.orderedGenProd_eq_basis`: ordered generator products $e_1 e_2 \cdots
  e_m$ and identification with exterior basis elements.
- `Papers.arxiv_2508_15628.monomialBasis`, `Papers.arxiv_2508_15628.monomialBasis_empty`,
  `Papers.arxiv_2508_15628.monomialBasis_singleton`,
  `Papers.arxiv_2508_15628.monomialBasis_eq_prod_sort`,
  `Papers.arxiv_2508_15628.monomialBasis_isBasis`: the monomial basis $B_E$ of `ExteriorAlgebra
  F L`.
- `Papers.arxiv_2508_15628.IsHomogeneousDeg`, `Papers.arxiv_2508_15628.IsZ2GradedSubmodule`,
  `Papers.arxiv_2508_15628.IsZ2GradedSubalgebra`, `Papers.arxiv_2508_15628.IsZ2GradedIdeal`:
  non-zero homogeneous degree predicate and $\mathbb{Z}_2$-graded substructures.
- `Papers.arxiv_2508_15628.trivialZ2Grading`,
  `Papers.arxiv_2508_15628.trivialZ2Grading_zero_eq_top`,
  `Papers.arxiv_2508_15628.trivialZ2Grading_one_eq_bot`: trivial $\mathbb{Z}_2$-grading $A
  \oplus \{0\}$.
- `Papers.arxiv_2508_15628.matrixTwoZ2Grading`,
  `Papers.arxiv_2508_15628.matrixTwoZ2Grading_zero_eq_span`,
  `Papers.arxiv_2508_15628.matrixTwoZ2Grading_one_eq_span`: $M_2(F)$ $\mathbb{Z}_2$-grading and
  explicit matrix-unit spans.
- `Papers.arxiv_2508_15628.canonicalGrassmannGrading`,
  `Papers.arxiv_2508_15628.canonicalGrassmannGrading_zero_eq_span`,
  `Papers.arxiv_2508_15628.canonicalGrassmannGrading_one_eq_span`,
  `Papers.arxiv_2508_15628.grassmannGen_mem_canonical_one`,
  `Papers.arxiv_2508_15628.odd_mul_odd_mem_even`,
  `Papers.arxiv_2508_15628.even_mul_odd_mem_odd`,
  `Papers.arxiv_2508_15628.canonicalGrassmannGrading_mul_parts`: canonical Grassmann grading
  $E_{\mathrm{can}}$.
- `Papers.arxiv_2508_15628.FreeSuperalgebra`, `Papers.arxiv_2508_15628.freeSuperWordDeg`,
  `Papers.arxiv_2508_15628.freeSuperGrading`,
  `Papers.arxiv_2508_15628.instGradedAlgebraFreeSuperGrading`,
  `Papers.arxiv_2508_15628.freeSuperGrading_zero_eq_span`,
  `Papers.arxiv_2508_15628.freeSuperGrading_one_eq_span`,
  `Papers.arxiv_2508_15628.freeSuperLift`: free associative superalgebra $F\langle Y \cup Z
  \rangle$ and its universal property.
- `Papers.arxiv_2508_15628.IsZ2GradedIdentity`, `Papers.arxiv_2508_15628.t2Ideal`,
  `Papers.arxiv_2508_15628.IsT2Ideal`, `Papers.arxiv_2508_15628.t2IdealSpan`,
  `Papers.arxiv_2508_15628.t2Ideal_isHomogeneous`,
  `Papers.arxiv_2508_15628.t2Ideal_map_gradedAlgHom_mem`,
  `Papers.arxiv_2508_15628.t2Ideal_eq_of_gradedAlgEquiv`: $\mathbb{Z}_2$-graded polynomial
  identities and $T_2$-ideals.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 1 (lines 88–98): standing field characteristic assumption, Grassmann generators $e_i$,
  monomial basis $B_E$, and anticommutation $e_i e_j = -e_j e_i$, $e_i^2 = 0$ —
  `ringChar_ne_two_iff_two_ne_zero`, `invertibleTwoOfCharNeTwo`, `grassmannGen`, `orderedGenProd`,
  `monomialBasis`.
- Section 2.1, Definition 1 (lines 170–183): superalgebras, homogeneous elements of degree $i$,
  and $\mathbb{Z}_2$-graded subspaces, subalgebras, and ideals — `IsHomogeneousDeg`,
  `IsZ2GradedSubmodule`, `IsZ2GradedSubalgebra`, `IsZ2GradedIdeal`.
- Section 2.1, Example 2 (lines 185–191): trivial $\mathbb{Z}_2$-grading — `trivialZ2Grading`,
  `trivialZ2Grading_zero_eq_top`, `trivialZ2Grading_one_eq_bot`.
- Section 2.1, Example 3 (lines 193–202): $\mathbb{Z}_2$-grading on $M_2(F)$ —
  `matrixTwoZ2Grading`, `matrixTwoZ2Grading_zero_eq_span`, `matrixTwoZ2Grading_one_eq_span`.
- Section 2.1, Example 4 (lines 204–217): canonical Grassmann grading $E_{\mathrm{can}}$ —
  `canonicalGrassmannGrading`, `canonicalGrassmannGrading_zero_eq_span`,
  `canonicalGrassmannGrading_one_eq_span`, `grassmannGen_mem_canonical_one`,
  `odd_mul_odd_mem_even`, `even_mul_odd_mem_odd`, `canonicalGrassmannGrading_mul_parts`.
- Section 2.1 (lines 221–256): free associative superalgebra $F\langle Y \cup Z \rangle$,
  universal property, $\mathbb{Z}_2$-graded polynomial identities, $T_2(A)$, and
  $\langle S \rangle_{T_2}$ — `FreeSuperalgebra`, `freeSuperGrading`,
  `instGradedAlgebraFreeSuperGrading`, `freeSuperLift`, `IsZ2GradedIdentity`, `t2Ideal`,
  `IsT2Ideal`, `t2IdealSpan`.

## Formalization Notes

None.
-/

public section

open scoped GradedAlgebra

namespace Papers.arxiv_2508_15628

/-! ### 1. Standing Grassmann algebra setup -/

section FieldChar

variable {F : Type*} [Field F]

/-- Over a field `F`, the ring characteristic satisfies `ringChar F ≠ 2` if and only if
`(2 : F) ≠ 0`. -/
theorem ringChar_ne_two_iff_two_ne_zero : ringChar F ≠ 2 ↔ (2 : F) ≠ 0 := by
  refine not_iff_not.mpr ⟨fun hchar ↦ ?_, fun htwo ↦ ?_⟩
  · have hdvd : ringChar F ∣ 2 := by rw [hchar]
    simpa using (ringChar.spec F 2).mpr hdvd
  · have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using htwo)
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
    · exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
    · rw [hzero] at hdvd
      exact absurd (zero_dvd_iff.mp hdvd) (by decide)

/-- Construct `Invertible (2 : F)` in a field `F` of characteristic different from `2`. -/
@[expose, instance_reducible]
def invertibleTwoOfCharNeTwo (h : ringChar F ≠ 2) : Invertible (2 : F) :=
  invertibleOfNonzero (ringChar_ne_two_iff_two_ne_zero.mp h)

end FieldChar

section GrassmannBasis

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The `i`-th canonical generator $e_i = \iota(b_i)$ of the Grassmann algebra
`ExteriorAlgebra F L` associated to a `ℕ+`-indexed basis `b : Module.Basis ℕ+ F L`. -/
@[expose]
noncomputable def grassmannGen (b : Module.Basis ℕ+ F L) (i : ℕ+) : ExteriorAlgebra F L :=
  ExteriorAlgebra.ι F (b i)

/-- Definitional unfolding of `grassmannGen`. -/
theorem grassmannGen_def (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i = ExteriorAlgebra.ι F (b i) := rfl

/-- Anticommutation relation $e_i e_j + e_j e_i = 0$ for Grassmann generators. -/
theorem grassmannGen_mul_add (b : Module.Basis ℕ+ F L) (i j : ℕ+) :
    grassmannGen b i * grassmannGen b j + grassmannGen b j * grassmannGen b i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap (b i) (b j)

/-- Signed anticommutation relation $e_i e_j = -(e_j e_i)$ for Grassmann generators. -/
theorem grassmannGen_mul_eq_neg_mul (b : Module.Basis ℕ+ F L) (i j : ℕ+) :
    grassmannGen b i * grassmannGen b j = -(grassmannGen b j * grassmannGen b i) :=
  eq_neg_of_add_eq_zero_left (grassmannGen_mul_add b i j)

/-- Every Grassmann generator squares to zero: $e_i^2 = 0$. -/
@[simp, grind =]
theorem grassmannGen_sq_eq_zero (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i ^ 2 = 0 := by
  rw [sq, grassmannGen_def, ExteriorAlgebra.ι_sq_zero]

/-- Self-product of any Grassmann generator vanishes: $e_i e_i = 0$. -/
@[simp, grind =]
theorem grassmannGen_mul_self (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i * grassmannGen b i = 0 :=
  ExteriorAlgebra.ι_sq_zero (b i)

/-- Every Grassmann generator $e_i$ over a field `F` is non-zero. -/
theorem grassmannGen_ne_zero (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i ≠ 0 := by
  rw [grassmannGen_def, ← TauCeti.ExteriorAlgebra.basis_singleton b i]
  exact b.ExteriorAlgebra.ne_zero {i}

/-- The initial segment `{1, 2, …, m}` in `ℕ+` of cardinality `m`. -/
@[expose] def orderedGenFinset (m : ℕ) : Finset ℕ+ :=
  (Finset.range m).map
    ⟨Nat.succPNat, Nat.succPNat_injective⟩

/-- Definitional unfolding of `orderedGenFinset`. -/
theorem orderedGenFinset_def (m : ℕ) :
    orderedGenFinset m =
      (Finset.range m).map ⟨Nat.succPNat, Nat.succPNat_injective⟩ := rfl

@[simp, grind =]
theorem orderedGenFinset_zero : orderedGenFinset 0 = ∅ := rfl

@[simp, grind =]
theorem card_orderedGenFinset (m : ℕ) : (orderedGenFinset m).card = m := by
  rw [orderedGenFinset_def, Finset.card_map, Finset.card_range]

/-- A positive natural `i : ℕ+` belongs to `orderedGenFinset m` if and only if `(i : ℕ) ≤ m`. -/
@[simp, grind =]
theorem mem_orderedGenFinset_iff {m : ℕ} {i : ℕ+} :
    i ∈ orderedGenFinset m ↔ (i : ℕ) ≤ m := by
  rw [orderedGenFinset_def, Finset.mem_map]
  refine ⟨fun ⟨k, hk, hik⟩ ↦ ?_, fun hi ↦ ⟨(i : ℕ) - 1, ?_, ?_⟩⟩
  · rw [← hik, Function.Embedding.coeFn_mk, Nat.succPNat_coe]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  · rw [Finset.mem_range]
    have hpos := i.pos
    omega
  · exact PNat.eq (Nat.sub_add_cancel i.pos)

/-- `orderedGenFinset` is injective on `ℕ`. -/
theorem orderedGenFinset_injective : Function.Injective orderedGenFinset := fun _ _ h ↦ by
  simpa using congrArg Finset.card h

private theorem sort_orderedGenFinset (m : ℕ) :
    (orderedGenFinset m).sort (· ≤ ·) =
      (List.finRange m).map fun k ↦ Nat.succPNat k.1 := by
  let emb : ℕ ↪ ℕ+ := ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hmono : StrictMonoOn emb (Finset.range m) := fun a _ b _ hab ↦ by
    change (Nat.succPNat a : ℕ) < (Nat.succPNat b : ℕ)
    rw [Nat.succPNat_coe, Nat.succPNat_coe]
    exact Nat.add_lt_add_right hab 1
  rw [orderedGenFinset_def, ← hmono.map_finsetSort, Finset.sort_range,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The ordered product $e_1 e_2 \cdots e_m$ of the first `m` Grassmann generators in
`ExteriorAlgebra F L`. -/
@[expose]
noncomputable def orderedGenProd (b : Module.Basis ℕ+ F L) (m : ℕ) : ExteriorAlgebra F L :=
  ((List.finRange m).map fun k ↦ grassmannGen b ⟨k.1 + 1, Nat.succ_pos _⟩).prod

/-- Definitional unfolding of `orderedGenProd`. -/
theorem orderedGenProd_def (b : Module.Basis ℕ+ F L) (m : ℕ) :
    orderedGenProd b m =
      ((List.finRange m).map fun k ↦ grassmannGen b ⟨k.1 + 1, Nat.succ_pos _⟩).prod := rfl

/-- The empty ordered product ($m = 0$) equals `1`. -/
@[simp, grind =]
theorem orderedGenProd_zero (b : Module.Basis ℕ+ F L) : orderedGenProd b 0 = 1 := by
  simp [orderedGenProd_def]

/-- Recurrence $e_1 \cdots e_{m+1} = (e_1 \cdots e_m) e_{m+1}$ for `orderedGenProd`. -/
theorem orderedGenProd_succ (b : Module.Basis ℕ+ F L) (m : ℕ) :
    orderedGenProd b (m + 1) = orderedGenProd b m * grassmannGen b ⟨m + 1, Nat.succ_pos _⟩ := by
  rw [orderedGenProd_def, List.finRange_succ_last, List.map_append, List.prod_append,
    List.map_map, List.map_singleton, List.prod_singleton]
  rfl

/-- Identification of `orderedGenProd b m` with the exterior basis vector
`b.ExteriorAlgebra (orderedGenFinset m)`. -/
theorem orderedGenProd_eq_basis (b : Module.Basis ℕ+ F L) (m : ℕ) :
    orderedGenProd b m = b.ExteriorAlgebra (orderedGenFinset m) := by
  rw [b.exteriorAlgebra_eq_prod_map_sort, sort_orderedGenFinset, List.map_map, List.map_map,
    orderedGenProd_def]
  rfl

/-- The sorted exterior monomial basis $B_E$ of `ExteriorAlgebra F L` indexed by finite subsets
`s : Finset ℕ+`, sending `∅` to `1` and `{i₁ < ⋯ < iₖ}` to $e_{i_1} \cdots e_{i_k}$. -/
@[expose]
noncomputable def monomialBasis (b : Module.Basis ℕ+ F L) (s : Finset ℕ+) :
    ExteriorAlgebra F L :=
  b.ExteriorAlgebra s

/-- Definitional unfolding of `monomialBasis`. -/
theorem monomialBasis_def (b : Module.Basis ℕ+ F L) (s : Finset ℕ+) :
    monomialBasis b s = b.ExteriorAlgebra s := rfl

/-- The empty index set corresponds to the unit `1` in `monomialBasis`. -/
@[simp, grind =]
theorem monomialBasis_empty (b : Module.Basis ℕ+ F L) : monomialBasis b ∅ = 1 := by
  rw [monomialBasis_def, b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_empty, List.map_nil,
    List.map_nil, List.prod_nil]

/-- A singleton index set `{i}` corresponds to the generator `grassmannGen b i`. -/
@[simp, grind =]
theorem monomialBasis_singleton (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    monomialBasis b {i} = grassmannGen b i := by
  rw [monomialBasis_def, TauCeti.ExteriorAlgebra.basis_singleton, grassmannGen_def]

/-- Every basis element `monomialBasis b s` equals the increasing product of `grassmannGen b` over
`s.sort (· ≤ ·)`. -/
theorem monomialBasis_eq_prod_sort (b : Module.Basis ℕ+ F L) (s : Finset ℕ+) :
    monomialBasis b s = ((s.sort (· ≤ ·)).map (grassmannGen b)).prod := by
  rw [monomialBasis_def, b.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  rfl

/-- Identification of `orderedGenProd b m` with `monomialBasis b (orderedGenFinset m)`. -/
theorem orderedGenProd_eq_monomialBasis (b : Module.Basis ℕ+ F L) (m : ℕ) :
    orderedGenProd b m = monomialBasis b (orderedGenFinset m) :=
  orderedGenProd_eq_basis b m

/-- The family `monomialBasis b` agrees with `b.ExteriorAlgebra` and forms an `F`-basis of
`ExteriorAlgebra F L` (linearly independent and spanning `⊤`). -/
theorem monomialBasis_isBasis (b : Module.Basis ℕ+ F L) :
    (b.ExteriorAlgebra : Finset ℕ+ → ExteriorAlgebra F L) = monomialBasis b ∧
      LinearIndependent F (monomialBasis b) ∧
      Submodule.span F (Set.range (monomialBasis b)) = ⊤ :=
  ⟨rfl, b.ExteriorAlgebra.linearIndependent, b.ExteriorAlgebra.span_eq⟩

end GrassmannBasis

/-! ### 2. $\mathbb{Z}_2$-graded substructures and canonical examples -/

section Z2GradedSubstructures

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- An element `a : A` is **homogeneous of degree `i`** (`‖a‖ = i`) with respect to `𝒜` if `a ≠ 0`
and `a ∈ 𝒜 i`. -/
@[expose] def IsHomogeneousDeg (𝒜 : ZMod 2 → Submodule F A) (a : A) (i : ZMod 2) : Prop :=
  a ≠ 0 ∧ a ∈ 𝒜 i

/-- Definitional unfolding of `IsHomogeneousDeg`. -/
theorem isHomogeneousDeg_def (𝒜 : ZMod 2 → Submodule F A) (a : A) (i : ZMod 2) :
    IsHomogeneousDeg 𝒜 a i = (a ≠ 0 ∧ a ∈ 𝒜 i) := rfl

@[simp, grind =]
theorem isHomogeneousDeg_iff {𝒜 : ZMod 2 → Submodule F A} {a : A} {i : ZMod 2} :
    IsHomogeneousDeg 𝒜 a i ↔ a ≠ 0 ∧ a ∈ 𝒜 i := Iff.rfl

/-- In an internally `ZMod 2`-graded `F`-algebra, the homogeneous degree of any non-zero
homogeneous element is unique. -/
theorem IsHomogeneousDeg.unique {𝒜 : ZMod 2 → Submodule F A} [GradedAlgebra 𝒜]
    {a : A} {i j : ZMod 2} (hi : IsHomogeneousDeg 𝒜 a i) (hj : IsHomogeneousDeg 𝒜 a j) :
    i = j := by
  by_contra hij
  have hbot : a ∈ 𝒜 0 ⊓ 𝒜 1 := by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨hi.2, hj.2⟩
    · exact ⟨hj.2, hi.2⟩
    · exact absurd rfl hij
  rw [Superalgebra.inf_eq_bot 𝒜, Submodule.mem_bot] at hbot
  exact hi.1 hbot

/-- An `F`-submodule `W` of a `ZMod 2`-graded `F`-algebra `(A, 𝒜)` is **$\mathbb{Z}_2$-graded** if
it is homogeneous under `DirectSum.SetLike.IsHomogeneous 𝒜`. -/
@[expose] def IsZ2GradedSubmodule (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (W : Submodule F A) : Prop :=
  DirectSum.SetLike.IsHomogeneous 𝒜 W

/-- Definitional unfolding of `IsZ2GradedSubmodule`. -/
theorem isZ2GradedSubmodule_def (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (W : Submodule F A) :
    IsZ2GradedSubmodule 𝒜 W = DirectSum.SetLike.IsHomogeneous 𝒜 W := rfl

/-- An `F`-submodule `W` is $\mathbb{Z}_2$-graded if and only if
`W = (W ⊓ 𝒜 0) ⊔ (W ⊓ 𝒜 1)`. -/
theorem isZ2GradedSubmodule_iff_sup_inf (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (W : Submodule F A) :
    IsZ2GradedSubmodule 𝒜 W ↔ (W ⊓ 𝒜 0) ⊔ (W ⊓ 𝒜 1) = W :=
  Superalgebra.isHomogeneous_gradedAlgebra_iff_sup_inf 𝒜 W

/-- The even and odd intersections `W ⊓ 𝒜 0` and `W ⊓ 𝒜 1` of any `F`-submodule `W` are disjoint. -/
theorem disjoint_inf_even_odd (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (W : Submodule F A) :
    Disjoint (W ⊓ 𝒜 0) (W ⊓ 𝒜 1) :=
  disjoint_iff_inf_le.mpr fun _ ⟨⟨_, hx0⟩, ⟨_, hx1⟩⟩ ↦ by
    have hbot : _ ∈ 𝒜 0 ⊓ 𝒜 1 := ⟨hx0, hx1⟩
    rwa [Superalgebra.inf_eq_bot 𝒜] at hbot

/-- An `F`-subalgebra `S` of a `ZMod 2`-graded `F`-algebra `(A, 𝒜)` is **$\mathbb{Z}_2$-graded** if
it is homogeneous under `DirectSum.SetLike.IsHomogeneous 𝒜`. -/
@[expose] def IsZ2GradedSubalgebra (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (S : Subalgebra F A) : Prop :=
  DirectSum.SetLike.IsHomogeneous 𝒜 S

/-- Definitional unfolding of `IsZ2GradedSubalgebra`. -/
theorem isZ2GradedSubalgebra_def (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (S : Subalgebra F A) :
    IsZ2GradedSubalgebra 𝒜 S = DirectSum.SetLike.IsHomogeneous 𝒜 S := rfl

/-- An `F`-subalgebra `S` is $\mathbb{Z}_2$-graded if and only if its underlying submodule splits
as `(S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1) = S`. -/
theorem isZ2GradedSubalgebra_iff_sup_inf (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (S : Subalgebra F A) :
    IsZ2GradedSubalgebra 𝒜 S ↔
      (Subalgebra.toSubmodule S ⊓ 𝒜 0) ⊔ (Subalgebra.toSubmodule S ⊓ 𝒜 1) =
        Subalgebra.toSubmodule S :=
  Superalgebra.isHomogeneous_gradedAlgebra_iff_sup_inf 𝒜 (Subalgebra.toSubmodule S)

/-- A two-sided ideal `I` of a `ZMod 2`-graded `F`-algebra `(A, 𝒜)` is **$\mathbb{Z}_2$-graded** if
it is homogeneous under `DirectSum.SetLike.IsHomogeneous 𝒜`. -/
@[expose] def IsZ2GradedIdeal (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (I : TwoSidedIdeal A) : Prop :=
  DirectSum.SetLike.IsHomogeneous 𝒜 I

/-- Definitional unfolding of `IsZ2GradedIdeal`. -/
theorem isZ2GradedIdeal_def (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (I : TwoSidedIdeal A) :
    IsZ2GradedIdeal 𝒜 I = DirectSum.SetLike.IsHomogeneous 𝒜 I := rfl

/-- A two-sided ideal `I` is $\mathbb{Z}_2$-graded if and only if its `F`-submodule splits as
`(I ⊓ 𝒜 0) ⊔ (I ⊓ 𝒜 1) = I`. -/
theorem isZ2GradedIdeal_iff_sup_inf (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (I : TwoSidedIdeal A) :
    IsZ2GradedIdeal 𝒜 I ↔
      (I.asIdeal.restrictScalars F ⊓ 𝒜 0) ⊔ (I.asIdeal.restrictScalars F ⊓ 𝒜 1) =
        I.asIdeal.restrictScalars F :=
  Superalgebra.isHomogeneous_gradedAlgebra_iff_sup_inf 𝒜 (I.asIdeal.restrictScalars F)

end Z2GradedSubstructures

section TrivialAndMatrixExamples

/-- The **trivial $\mathbb{Z}_2$-grading** $A = A \oplus \{0\}$ on any `F`-algebra `A`, realized via
`Superalgebra.purelyEvenGrading F A`. -/
@[expose] def trivialZ2Grading (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    ZMod 2 → Submodule F A :=
  Superalgebra.purelyEvenGrading F A

/-- Definitional unfolding of `trivialZ2Grading`. -/
theorem trivialZ2Grading_def (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    trivialZ2Grading F A = Superalgebra.purelyEvenGrading F A := rfl

/-- Computable `GradedAlgebra` instance on `trivialZ2Grading F A`. -/
instance instGradedAlgebraTrivialZ2Grading (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    GradedAlgebra (trivialZ2Grading F A) :=
  Superalgebra.instGradedAlgebraPurelyEvenGrading F A

/-- The even component of `trivialZ2Grading F A` is the whole algebra `⊤`. -/
@[simp, grind =]
theorem trivialZ2Grading_zero_eq_top (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    trivialZ2Grading F A 0 = ⊤ := by
  rw [trivialZ2Grading_def, Superalgebra.purelyEvenGrading_zero]

/-- The odd component of `trivialZ2Grading F A` is the zero subspace `⊥`. -/
@[simp, grind =]
theorem trivialZ2Grading_one_eq_bot (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    trivialZ2Grading F A 1 = ⊥ := by
  rw [trivialZ2Grading_def, Superalgebra.purelyEvenGrading_one]

/-- The checkerboard **$\mathbb{Z}_2$-grading on $M_2(F)$** (`Matrix (Fin 2) (Fin 2) F`), realized
via `Superalgebra.checkerboardGrading F`. -/
@[expose] def matrixTwoZ2Grading (F : Type*) [Field F] :
    ZMod 2 → Submodule F (Matrix (Fin 2) (Fin 2) F) :=
  Superalgebra.checkerboardGrading F

/-- Definitional unfolding of `matrixTwoZ2Grading`. -/
theorem matrixTwoZ2Grading_def (F : Type*) [Field F] :
    matrixTwoZ2Grading F = Superalgebra.checkerboardGrading F := rfl

/-- Computable `GradedAlgebra` instance on `matrixTwoZ2Grading F`. -/
instance instGradedAlgebraMatrixTwoZ2Grading (F : Type*) [Field F] :
    GradedAlgebra (matrixTwoZ2Grading F) :=
  Superalgebra.instGradedAlgebraCheckerboardGrading F

/-- The even component of `matrixTwoZ2Grading F` is spanned by the diagonal matrix units $e_{11}$
and $e_{22}$ (`Matrix.single 0 0 1` and `Matrix.single 1 1 1`). -/
theorem matrixTwoZ2Grading_zero_eq_span (F : Type*) [Field F] :
    matrixTwoZ2Grading F 0 =
      Submodule.span F {Matrix.single 0 0 1, Matrix.single 1 1 1} := by
  apply le_antisymm
  · intro M hM
    rw [matrixTwoZ2Grading_def, Superalgebra.mem_checkerboardGrading_iff] at hM
    have h01 : M 0 1 = 0 := hM 0 1 (by simp)
    have h10 : M 1 0 = 0 := hM 1 0 (by simp)
    have hdecomp : M = M 0 0 • Matrix.single 0 0 (1 : F) + M 1 1 • Matrix.single 1 1 (1 : F) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    rw [hdecomp]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl)
    · rw [SetLike.mem_coe, matrixTwoZ2Grading_def, Superalgebra.mem_checkerboardGrading_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | simp
    · rw [SetLike.mem_coe, matrixTwoZ2Grading_def, Superalgebra.mem_checkerboardGrading_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | simp

/-- The odd component of `matrixTwoZ2Grading F` is spanned by the off-diagonal matrix units
$e_{12}$ and $e_{21}$ (`Matrix.single 0 1 1` and `Matrix.single 1 0 1`). -/
theorem matrixTwoZ2Grading_one_eq_span (F : Type*) [Field F] :
    matrixTwoZ2Grading F 1 =
      Submodule.span F {Matrix.single 0 1 1, Matrix.single 1 0 1} := by
  apply le_antisymm
  · intro M hM
    rw [matrixTwoZ2Grading_def, Superalgebra.mem_checkerboardGrading_iff] at hM
    have h00 : M 0 0 = 0 := hM 0 0 (by simp)
    have h11 : M 1 1 = 0 := hM 1 1 (by simp)
    have hdecomp : M = M 0 1 • Matrix.single 0 1 (1 : F) + M 1 0 • Matrix.single 1 0 (1 : F) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h11]
    rw [hdecomp]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl)
    · rw [SetLike.mem_coe, matrixTwoZ2Grading_def, Superalgebra.mem_checkerboardGrading_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | simp
    · rw [SetLike.mem_coe, matrixTwoZ2Grading_def, Superalgebra.mem_checkerboardGrading_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | simp

end TrivialAndMatrixExamples

section CanonicalGrassmannGrading

/-- The **canonical $\mathbb{Z}_2$-grading** $E_{\mathrm{can}} = E_{(0)} \oplus E_{(1)}$ on the
Grassmann algebra `ExteriorAlgebra F L`, realized as `CliffordAlgebra.evenOdd 0`. -/
@[expose] def canonicalGrassmannGrading (F L : Type*) [Field F] [AddCommGroup L] [Module F L] :
    ZMod 2 → Submodule F (ExteriorAlgebra F L) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm F L)

/-- Definitional unfolding of `canonicalGrassmannGrading`. -/
theorem canonicalGrassmannGrading_def (F L : Type*) [Field F] [AddCommGroup L] [Module F L] :
    canonicalGrassmannGrading F L = CliffordAlgebra.evenOdd (0 : QuadraticForm F L) := rfl

/-- Canonical `GradedAlgebra` instance on `canonicalGrassmannGrading F L`. -/
noncomputable instance instGradedAlgebraCanonicalGrassmannGrading (F L : Type*) [Field F]
    [AddCommGroup L] [Module F L] :
    GradedAlgebra (canonicalGrassmannGrading F L) :=
  inferInstanceAs (GradedAlgebra (CliffordAlgebra.evenOdd (0 : QuadraticForm F L)))

/-- Koszul supercommutativity of `canonicalGrassmannGrading F L`. -/
instance instIsSuperCommutativeCanonicalGrassmannGrading (F L : Type*) [Field F]
    [AddCommGroup L] [Module F L] :
    Superalgebra.IsSuperCommutative (canonicalGrassmannGrading F L) :=
  Superalgebra.instIsSuperCommutativeExteriorAlgebra F L

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

private lemma zmod_two_natCast_eq_zero_iff_even {n : ℕ} :
    ((n : ZMod 2) = 0) ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmod_two_natCast_eq_one_iff_odd {n : ℕ} :
    ((n : ZMod 2) = 1) ↔ Odd n := by
  rw [Nat.odd_iff, ← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma canonicalGrassmannGrading_eq_span_of_pred {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι F L) (d : ZMod 2) (P : ℕ → Prop)
    (hP : ∀ n : ℕ, ((n : ZMod 2) = d) ↔ P n) :
    canonicalGrassmannGrading F L d =
      Submodule.span F {x | ∃ s : Finset ι, P s.card ∧ b.ExteriorAlgebra s = x} := by
  classical
  apply le_antisymm
  · intro x hx
    rw [canonicalGrassmannGrading_def, b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero] at hx
    have hsum :
        x = ∑ s ∈ (b.ExteriorAlgebra.repr x).support,
          (b.ExteriorAlgebra.repr x s) • b.ExteriorAlgebra s := by
      have hlin := b.ExteriorAlgebra.linearCombination_repr x
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    rw [hsum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hne : b.ExteriorAlgebra.repr x s ≠ 0 := Finsupp.mem_support_iff.mp hs
    have hcard : (s.card : ZMod 2) = d := by
      by_contra hcd
      exact hne (hx s hcd)
    exact ⟨s, (hP s.card).mp hcard, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, canonicalGrassmannGrading_def, ← (hP s.card).mpr hs]
    exact b.exteriorAlgebra_mem_evenOdd_card s

/-- The even component $E_{(0)}$ of `canonicalGrassmannGrading F L` is the span of all exterior
monomials `b.ExteriorAlgebra s` of even length (`Even s.card`, including $1$ for
$s = \emptyset$). -/
theorem canonicalGrassmannGrading_zero_eq_span {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι F L) :
    canonicalGrassmannGrading F L 0 =
      Submodule.span F {x | ∃ s : Finset ι, Even s.card ∧ b.ExteriorAlgebra s = x} :=
  canonicalGrassmannGrading_eq_span_of_pred b 0 Even fun _ ↦ zmod_two_natCast_eq_zero_iff_even

/-- The odd component $E_{(1)}$ of `canonicalGrassmannGrading F L` is the span of all exterior
monomials `b.ExteriorAlgebra s` of odd length (`Odd s.card`). -/
theorem canonicalGrassmannGrading_one_eq_span {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι F L) :
    canonicalGrassmannGrading F L 1 =
      Submodule.span F {x | ∃ s : Finset ι, Odd s.card ∧ b.ExteriorAlgebra s = x} :=
  canonicalGrassmannGrading_eq_span_of_pred b 1 Odd fun _ ↦ zmod_two_natCast_eq_one_iff_odd

/-- Every Grassmann generator `grassmannGen b i` belongs to the odd component
`canonicalGrassmannGrading F L 1`. -/
theorem grassmannGen_mem_canonical_one (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i ∈ canonicalGrassmannGrading F L 1 := by
  rw [canonicalGrassmannGrading_def, grassmannGen_def]
  exact CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm F L) (b i)

/-- Every Grassmann generator `grassmannGen b i` is homogeneous of degree `1` (`‖eᵢ‖ = 1`) in
`canonicalGrassmannGrading F L`. -/
theorem isHomogeneousDeg_grassmannGen_canonical (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    IsHomogeneousDeg (canonicalGrassmannGrading F L) (grassmannGen b i) 1 :=
  ⟨grassmannGen_ne_zero b i, grassmannGen_mem_canonical_one b i⟩

/-- Product of two even elements in `canonicalGrassmannGrading F L` is even. -/
theorem even_mul_even_mem_even {x y : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 0) (hy : y ∈ canonicalGrassmannGrading F L 0) :
    x * y ∈ canonicalGrassmannGrading F L 0 := by
  simpa using SetLike.mul_mem_graded hx hy

/-- Product of two odd elements in `canonicalGrassmannGrading F L` is even. -/
theorem odd_mul_odd_mem_even {x y : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 1) (hy : y ∈ canonicalGrassmannGrading F L 1) :
    x * y ∈ canonicalGrassmannGrading F L 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [← h11]
  exact SetLike.mul_mem_graded hx hy

/-- Product of an even element and an odd element in `canonicalGrassmannGrading F L` is odd. -/
theorem even_mul_odd_mem_odd {x y : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 0) (hy : y ∈ canonicalGrassmannGrading F L 1) :
    x * y ∈ canonicalGrassmannGrading F L 1 := by
  simpa using SetLike.mul_mem_graded hx hy

/-- Product of an odd element and an even element in `canonicalGrassmannGrading F L` is odd. -/
theorem odd_mul_even_mem_odd {x y : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 1) (hy : y ∈ canonicalGrassmannGrading F L 0) :
    x * y ∈ canonicalGrassmannGrading F L 1 := by
  simpa using SetLike.mul_mem_graded hx hy

/-- Submodule-product inclusions $E_{(0)} E_{(0)} + E_{(1)} E_{(1)} \subseteq E_{(0)}$ and
$E_{(0)} E_{(1)} + E_{(1)} E_{(0)} \subseteq E_{(1)}$ for `canonicalGrassmannGrading F L`. -/
theorem canonicalGrassmannGrading_mul_parts :
    canonicalGrassmannGrading F L 0 * canonicalGrassmannGrading F L 0 +
        canonicalGrassmannGrading F L 1 * canonicalGrassmannGrading F L 1 ≤
      canonicalGrassmannGrading F L 0 ∧
    canonicalGrassmannGrading F L 0 * canonicalGrassmannGrading F L 1 +
        canonicalGrassmannGrading F L 1 * canonicalGrassmannGrading F L 0 ≤
      canonicalGrassmannGrading F L 1 := by
  refine ⟨sup_le (Submodule.mul_le.mpr fun _ hx _ hy ↦ even_mul_even_mem_even hx hy)
      (Submodule.mul_le.mpr fun _ hx _ hy ↦ odd_mul_odd_mem_even hx hy),
    sup_le (Submodule.mul_le.mpr fun _ hx _ hy ↦ even_mul_odd_mem_odd hx hy)
      (Submodule.mul_le.mpr fun _ hx _ hy ↦ odd_mul_even_mem_odd hx hy)⟩

end CanonicalGrassmannGrading

/-! ### 3. Free superalgebra $F\langle Y \cup Z \rangle$, $\mathbb{Z}_2$-graded identities,
and $T_2$-ideals -/

section FreeSuperalgebra

/-- The free associative superalgebra $F\langle Y \cup Z \rangle$ on countably many even variables
(`Sum.inl y` for `y : ℕ`) and countably many odd variables (`Sum.inr z` for `z : ℕ`), realized as
`FreeAlgebra F (ℕ ⊕ ℕ)`. -/
abbrev FreeSuperalgebra (F : Type*) [Field F] :=
  FreeAlgebra F (ℕ ⊕ ℕ)

/-- The `ZMod 2`-degree of a word `w : FreeMonoid (ℕ ⊕ ℕ)`, counting the number of odd (`Sum.inr`)
variables modulo `2`. -/
@[expose] def freeSuperWordDeg (w : FreeMonoid (ℕ ⊕ ℕ)) : ZMod 2 :=
  ((w.toList.countP Sum.isRight : ℕ) : ZMod 2)

/-- Definitional unfolding of `freeSuperWordDeg`. -/
theorem freeSuperWordDeg_def (w : FreeMonoid (ℕ ⊕ ℕ)) :
    freeSuperWordDeg w = ((w.toList.countP Sum.isRight : ℕ) : ZMod 2) := rfl

@[simp, grind =]
theorem freeSuperWordDeg_one : freeSuperWordDeg 1 = 0 := rfl

@[simp, grind =]
theorem freeSuperWordDeg_of_inl (y : ℕ) : freeSuperWordDeg (FreeMonoid.of (Sum.inl y)) = 0 := rfl

@[simp, grind =]
theorem freeSuperWordDeg_of_inr (z : ℕ) : freeSuperWordDeg (FreeMonoid.of (Sum.inr z)) = 1 := rfl

@[simp, grind =]
theorem freeSuperWordDeg_of (x : ℕ ⊕ ℕ) :
    freeSuperWordDeg (FreeMonoid.of x) = if x.isRight then 1 else 0 := by
  cases x <;> rfl

@[simp, grind =]
theorem freeSuperWordDeg_mul (u v : FreeMonoid (ℕ ⊕ ℕ)) :
    freeSuperWordDeg (u * v) = freeSuperWordDeg u + freeSuperWordDeg v := by
  rw [freeSuperWordDeg_def, freeSuperWordDeg_def, freeSuperWordDeg_def, FreeMonoid.toList_mul,
    List.countP_append, Nat.cast_add]

@[simp, grind =]
theorem freeSuperWordDeg_ofList (l : List (ℕ ⊕ ℕ)) :
    freeSuperWordDeg (FreeMonoid.ofList l) = ((l.countP Sum.isRight : ℕ) : ZMod 2) := by
  rw [freeSuperWordDeg_def, FreeMonoid.toList_ofList]

/-- The monomial `(w.toList.map (FreeAlgebra.ι F)).prod` in `FreeAlgebra F (ℕ ⊕ ℕ)` corresponding
to a word `w : FreeMonoid (ℕ ⊕ ℕ)`. -/
@[expose] def freeSuperMonomial (F : Type*) [Field F] (w : FreeMonoid (ℕ ⊕ ℕ)) :
    FreeAlgebra F (ℕ ⊕ ℕ) :=
  (w.toList.map (FreeAlgebra.ι F)).prod

/-- Definitional unfolding of `freeSuperMonomial`. -/
theorem freeSuperMonomial_def (F : Type*) [Field F] (w : FreeMonoid (ℕ ⊕ ℕ)) :
    freeSuperMonomial F w = (w.toList.map (FreeAlgebra.ι F)).prod := rfl

/-- The internal `ZMod 2`-grading on `FreeAlgebra F (ℕ ⊕ ℕ)` in which `Sum.inl y` (`Y`) has degree
`0` and `Sum.inr z` (`Z`) has degree `1`. -/
@[expose]
noncomputable def freeSuperGrading (F : Type*) [Field F] (d : ZMod 2) :
    Submodule F (FreeAlgebra F (ℕ ⊕ ℕ)) where
  carrier := {f : FreeAlgebra F (ℕ ⊕ ℕ) |
    ∀ w : FreeMonoid (ℕ ⊕ ℕ), FreeAlgebra.wordCoeff f w ≠ 0 → freeSuperWordDeg w = d}
  zero_mem' w hw := absurd (FreeAlgebra.wordCoeff_zero w) hw
  add_mem' {a b} ha hb w hw := by
    rw [FreeAlgebra.wordCoeff_add] at hw
    by_cases hwa : FreeAlgebra.wordCoeff a w = 0
    · exact hb w fun hwb ↦ hw (by rw [hwa, hwb, add_zero])
    · exact ha w hwa
  smul_mem' r {a} ha w hw := by
    rw [FreeAlgebra.wordCoeff_smul, smul_eq_mul] at hw
    exact ha w fun hwa ↦ hw (by rw [hwa, mul_zero])

/-- Carrier characterization of `freeSuperGrading`. -/
theorem freeSuperGrading_def (F : Type*) [Field F] (d : ZMod 2) :
    (freeSuperGrading F d : Set (FreeAlgebra F (ℕ ⊕ ℕ))) =
      {f : FreeAlgebra F (ℕ ⊕ ℕ) |
        ∀ w : FreeMonoid (ℕ ⊕ ℕ), FreeAlgebra.wordCoeff f w ≠ 0 → freeSuperWordDeg w = d} := rfl

@[simp, grind =]
theorem mem_freeSuperGrading_iff {F : Type*} [Field F] {d : ZMod 2}
    {f : FreeAlgebra F (ℕ ⊕ ℕ)} :
    f ∈ freeSuperGrading F d ↔
      ∀ w : FreeMonoid (ℕ ⊕ ℕ), FreeAlgebra.wordCoeff f w ≠ 0 → freeSuperWordDeg w = d :=
  Iff.rfl

/-- Every generator `FreeAlgebra.ι F x` belongs to `freeSuperGrading F` in degree `0` for
`x = Sum.inl y` and degree `1` for `x = Sum.inr z`. -/
theorem ι_mem_freeSuperGrading {F : Type*} [Field F] (x : ℕ ⊕ ℕ) :
    FreeAlgebra.ι F x ∈ freeSuperGrading F (if x.isRight then 1 else 0) := by
  intro w hw
  rw [FreeAlgebra.wordCoeff_ι] at hw
  have hwl : w.toList = [x] := by
    by_contra hne
    simp [hne] at hw
  have hweq : w = FreeMonoid.of x := FreeMonoid.ext (by simpa using hwl)
  rw [hweq, freeSuperWordDeg_of]

/-- Even generators `FreeAlgebra.ι F (Sum.inl y)` ($y \in Y$) have degree `0` in
`freeSuperGrading F`. -/
theorem ι_inl_mem_freeSuperGrading_zero {F : Type*} [Field F] (y : ℕ) :
    FreeAlgebra.ι F (Sum.inl y) ∈ freeSuperGrading F 0 :=
  ι_mem_freeSuperGrading (Sum.inl y)

/-- Odd generators `FreeAlgebra.ι F (Sum.inr z)` ($z \in Z$) have degree `1` in
`freeSuperGrading F`. -/
theorem ι_inr_mem_freeSuperGrading_one {F : Type*} [Field F] (z : ℕ) :
    FreeAlgebra.ι F (Sum.inr z) ∈ freeSuperGrading F 1 :=
  ι_mem_freeSuperGrading (Sum.inr z)

/-- Multiplicative `SetLike.GradedMonoid` instance on `freeSuperGrading F`. -/
noncomputable instance instSetLikeGradedMonoidFreeSuperGrading (F : Type*) [Field F] :
    SetLike.GradedMonoid (freeSuperGrading F) where
  one_mem w hw := by
    rw [FreeAlgebra.wordCoeff_one] at hw
    have hwl : w.toList = [] := by
      by_contra hne
      simp [hne] at hw
    have hw1 : w = 1 := FreeMonoid.ext (by simpa using hwl)
    rw [hw1, freeSuperWordDeg_one]
  mul_mem _ _ a b ha hb w hw := by
    classical
    rw [FreeAlgebra.wordCoeff_def, map_mul FreeAlgebra.equivMonoidAlgebraFreeMonoid a b,
      MonoidAlgebra.coeff_mul, Finsupp.sum] at hw
    obtain ⟨u, hu_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Finsupp.sum] at hsum_ne
    obtain ⟨v, hv_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have huv : u * v = w := by
      by_contra hne
      simp [hne] at hterm_ne
    have hu : FreeAlgebra.wordCoeff a u ≠ 0 := by
      simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hu_mem
    have hv : FreeAlgebra.wordCoeff b v ≠ 0 := by
      simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hv_mem
    rw [← huv, freeSuperWordDeg_mul, ha u hu, hb v hv]

/-- Every list product `(l.map (FreeAlgebra.ι F)).prod` is homogeneous of degree
`((l.countP Sum.isRight : ℕ) : ZMod 2)` in `freeSuperGrading F`. -/
theorem list_prod_map_ι_mem_freeSuperGrading {F : Type*} [Field F] (l : List (ℕ ⊕ ℕ)) :
    (l.map (FreeAlgebra.ι F)).prod ∈
      freeSuperGrading F ((l.countP Sum.isRight : ℕ) : ZMod 2) := by
  induction l with
  | nil =>
    simpa using SetLike.one_mem_graded (freeSuperGrading F)
  | cons x xs ih =>
    have hdeg :
        (((x :: xs).countP Sum.isRight : ℕ) : ZMod 2) =
          (if x.isRight then 1 else 0) + ((xs.countP Sum.isRight : ℕ) : ZMod 2) := by
      cases x <;> simp [List.countP_cons, add_comm]
    rw [List.map_cons, List.prod_cons, hdeg]
    exact SetLike.GradedMul.mul_mem (ι_mem_freeSuperGrading x) ih

/-- Every monomial `freeSuperMonomial F w` belongs to `freeSuperGrading F (freeSuperWordDeg w)`. -/
theorem freeSuperMonomial_mem_freeSuperGrading {F : Type*} [Field F] (w : FreeMonoid (ℕ ⊕ ℕ)) :
    freeSuperMonomial F w ∈ freeSuperGrading F (freeSuperWordDeg w) :=
  list_prod_map_ι_mem_freeSuperGrading w.toList

private theorem freeSuperGrading_lift_list_prod_map_ι {F : Type*} [Field F] (l : List (ℕ ⊕ ℕ)) :
    FreeAlgebra.lift F (fun x : ℕ ⊕ ℕ ↦
        DirectSum.of (fun d ↦ freeSuperGrading F d) (if x.isRight then 1 else 0)
          ⟨FreeAlgebra.ι F x, ι_mem_freeSuperGrading x⟩)
        ((l.map (FreeAlgebra.ι F)).prod) =
      DirectSum.of (fun d ↦ freeSuperGrading F d)
        ((l.countP Sum.isRight : ℕ) : ZMod 2)
        ⟨(l.map (FreeAlgebra.ι F)).prod, list_prod_map_ι_mem_freeSuperGrading l⟩ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one]
    rfl
  | cons x xs ih =>
    conv_lhs => rw [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply, ih]
    rw [DirectSum.of_mul_of]
    have hdeg :
        (if x.isRight then (1 : ZMod 2) else 0) + ((xs.countP Sum.isRight : ℕ) : ZMod 2) =
          (((x :: xs).countP Sum.isRight : ℕ) : ZMod 2) := by
      cases x <;> simp [List.countP_cons, add_comm]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdeg rfl)

/-- Internal `ZMod 2`-graded `F`-superalgebra structure on `FreeAlgebra F (ℕ ⊕ ℕ)`. -/
noncomputable instance instGradedAlgebraFreeSuperGrading (F : Type*) [Field F] :
    GradedAlgebra (freeSuperGrading F) :=
  GradedAlgebra.ofAlgHom (freeSuperGrading F)
    (FreeAlgebra.lift F fun x : ℕ ⊕ ℕ ↦
      DirectSum.of (fun d ↦ freeSuperGrading F d) (if x.isRight then 1 else 0)
        ⟨FreeAlgebra.ι F x, ι_mem_freeSuperGrading x⟩)
    (by
      ext x
      simp)
    (fun d ⟨f, hf⟩ ↦ by
      classical
      dsimp only
      conv_lhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f]
      rw [map_sum]
      let term : FreeMonoid (ℕ ⊕ ℕ) → freeSuperGrading F d := fun w ↦
        if hw : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support then
          ⟨FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι F)).prod, by
            have hw_ne : FreeAlgebra.wordCoeff f w ≠ 0 := by
              simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw
            have hdeg : ((w.toList.countP Sum.isRight : ℕ) : ZMod 2) = d := hf w hw_ne
            exact Submodule.smul_mem _ _ (hdeg ▸ list_prod_map_ι_mem_freeSuperGrading w.toList)⟩
        else 0
      have hterm : ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
          FreeAlgebra.lift F (fun x : ℕ ⊕ ℕ ↦
              DirectSum.of (fun c ↦ freeSuperGrading F c) (if x.isRight then 1 else 0)
                ⟨FreeAlgebra.ι F x, ι_mem_freeSuperGrading x⟩)
              (FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι F)).prod) =
            DirectSum.of (fun c ↦ freeSuperGrading F c) d (term w) := by
        intro w hw
        have hw_ne : FreeAlgebra.wordCoeff f w ≠ 0 := by
          simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw
        have hdeg : ((w.toList.countP Sum.isRight : ℕ) : ZMod 2) = d := hf w hw_ne
        rw [map_smul, freeSuperGrading_lift_list_prod_map_ι,
          ← DirectSum.of_smul F ((w.toList.countP Sum.isRight : ℕ) : ZMod 2)]
        simp only [term, hw, ↓reduceDIte]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdeg rfl)
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have hsum_eq :
          (∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
              (term w : FreeAlgebra F (ℕ ⊕ ℕ))) =
            ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
              FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι F)).prod :=
        Finset.sum_congr rfl fun w hw ↦ by simp only [term, hw, ↓reduceDIte]
      exact hsum_eq.trans (FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f).symm)

private lemma freeSuperGrading_eq_span_of_pred (F : Type*) [Field F] (d : ZMod 2)
    (P : ℕ → Prop) (hP : ∀ n : ℕ, ((n : ZMod 2) = d) ↔ P n) :
    freeSuperGrading F d =
      Submodule.span F
        {m | ∃ w : FreeMonoid (ℕ ⊕ ℕ),
          P (w.toList.countP Sum.isRight) ∧ freeSuperMonomial F w = m} := by
  classical
  apply le_antisymm
  · intro f hf
    rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f]
    refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hw_ne : FreeAlgebra.wordCoeff f w ≠ 0 := by
      simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw
    exact ⟨w, (hP _).mp (hf w hw_ne), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe]
    have hdeg : freeSuperWordDeg w = d := (hP _).mpr hw
    exact hdeg ▸ freeSuperMonomial_mem_freeSuperGrading w

/-- The even part of `freeSuperGrading F` is spanned by all monomials `freeSuperMonomial F w`
containing an even number of odd (`Z`) variables. -/
theorem freeSuperGrading_zero_eq_span (F : Type*) [Field F] :
    freeSuperGrading F 0 =
      Submodule.span F
        {m | ∃ w : FreeMonoid (ℕ ⊕ ℕ),
          Even (w.toList.countP Sum.isRight) ∧ freeSuperMonomial F w = m} :=
  freeSuperGrading_eq_span_of_pred F 0 Even fun _ ↦ zmod_two_natCast_eq_zero_iff_even

/-- The odd part of `freeSuperGrading F` is spanned by all monomials `freeSuperMonomial F w`
containing an odd number of odd (`Z`) variables. -/
theorem freeSuperGrading_one_eq_span (F : Type*) [Field F] :
    freeSuperGrading F 1 =
      Submodule.span F
        {m | ∃ w : FreeMonoid (ℕ ⊕ ℕ),
          Odd (w.toList.countP Sum.isRight) ∧ freeSuperMonomial F w = m} :=
  freeSuperGrading_eq_span_of_pred F 1 Odd fun _ ↦ zmod_two_natCast_eq_one_iff_odd

section UniversalProperty

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Any valuation sending `Sum.inl y` into `𝒜 0` and `Sum.inr z` into `𝒜 1` maps each generator
list product `(l.map (FreeAlgebra.ι F)).prod` into `𝒜 ((l.countP Sum.isRight : ℕ) : ZMod 2)`. -/
theorem lift_list_prod_map_ι_mem_of_graded {𝒜 : ZMod 2 → Submodule F A}
    [SetLike.GradedMonoid 𝒜] {φ : ℕ ⊕ ℕ → A}
    (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1)
    (l : List (ℕ ⊕ ℕ)) :
    FreeAlgebra.lift F φ ((l.map (FreeAlgebra.ι F)).prod) ∈
      𝒜 ((l.countP Sum.isRight : ℕ) : ZMod 2) := by
  induction l with
  | nil =>
    simpa using SetLike.one_mem_graded 𝒜
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply]
    cases x with
    | inl y =>
      simpa [List.countP_cons] using SetLike.GradedMul.mul_mem (h0 y) ih
    | inr z =>
      have hdeg :
          (((Sum.inr z :: xs).countP Sum.isRight : ℕ) : ZMod 2) =
            1 + ((xs.countP Sum.isRight : ℕ) : ZMod 2) := by
        simp [List.countP_cons, add_comm]
      rw [hdeg]
      exact SetLike.GradedMul.mul_mem (h1 z) ih

/-- Lifting a parity-preserving valuation `φ : ℕ ⊕ ℕ → A` maps `freeSuperGrading F d` into
`𝒜 d`. -/
theorem lift_mem_of_mem_freeSuperGrading {𝒜 : ZMod 2 → Submodule F A}
    [SetLike.GradedMonoid 𝒜] {φ : ℕ ⊕ ℕ → A}
    (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1)
    {d : ZMod 2} {f : FreeAlgebra F (ℕ ⊕ ℕ)} (hf : f ∈ freeSuperGrading F d) :
    FreeAlgebra.lift F φ f ∈ 𝒜 d := by
  rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f, map_sum]
  refine Submodule.sum_mem (𝒜 d) fun w hw ↦ ?_
  have hw_ne : FreeAlgebra.wordCoeff f w ≠ 0 := by
    simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw
  have hdeg : ((w.toList.countP Sum.isRight : ℕ) : ZMod 2) = d := hf w hw_ne
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hdeg ▸ lift_list_prod_map_ι_mem_of_graded h0 h1 w.toList)

/-- Universal property of `FreeSuperalgebra F`: any map `φ : ℕ ⊕ ℕ → A` sending `Sum.inl y` into
`𝒜 0` and `Sum.inr z` into `𝒜 1` lifts to a `GradedAlgHom` `freeSuperGrading F →ₐᵍ[F] 𝒜`. -/
@[expose]
noncomputable def freeSuperLift (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A)
    (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0)
    (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) :
    freeSuperGrading F →ₐᵍ[F] 𝒜 where
  toAlgHom := FreeAlgebra.lift F φ
  map_mem hf := lift_mem_of_mem_freeSuperGrading h0 h1 hf

/-- Definitional unfolding of `freeSuperLift`. -/
theorem freeSuperLift_def (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A) (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) :
    freeSuperLift 𝒜 φ h0 h1 =
      { toAlgHom := FreeAlgebra.lift F φ
        map_mem := fun hf ↦ lift_mem_of_mem_freeSuperGrading h0 h1 hf } := rfl

@[simp, grind =]
theorem toAlgHom_freeSuperLift (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A) (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) :
    (freeSuperLift 𝒜 φ h0 h1).toAlgHom = FreeAlgebra.lift F φ := rfl

@[simp, grind =]
theorem freeSuperLift_apply (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A) (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1)
    (f : FreeAlgebra F (ℕ ⊕ ℕ)) :
    freeSuperLift 𝒜 φ h0 h1 f = FreeAlgebra.lift F φ f := rfl

@[grind =]
theorem freeSuperLift_ι (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A) (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1)
    (x : ℕ ⊕ ℕ) :
    freeSuperLift 𝒜 φ h0 h1 (FreeAlgebra.ι F x) = φ x :=
  FreeAlgebra.lift_ι_apply φ x

/-- Two graded `F`-algebra homomorphisms out of `freeSuperGrading F` coincide if they agree on all
generators `FreeAlgebra.ι F x`. -/
theorem freeSuperGradedAlgHom_ext {𝒜 : ZMod 2 → Submodule F A} [GradedAlgebra 𝒜]
    {ψ₁ ψ₂ : freeSuperGrading F →ₐᵍ[F] 𝒜}
    (h : ∀ x : ℕ ⊕ ℕ, ψ₁ (FreeAlgebra.ι F x) = ψ₂ (FreeAlgebra.ι F x)) :
    ψ₁ = ψ₂ :=
  GradedAlgHom.coe_toAlgHom_injective (FreeAlgebra.hom_ext (funext h))

/-- Uniqueness in the universal property of `freeSuperLift`: any `ψ : freeSuperGrading F →ₐᵍ[F] 𝒜`
extending `φ` equals `freeSuperLift 𝒜 φ h0 h1`. -/
theorem freeSuperLift_unique (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A) (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1)
    {ψ : freeSuperGrading F →ₐᵍ[F] 𝒜}
    (hψ : ∀ x : ℕ ⊕ ℕ, ψ (FreeAlgebra.ι F x) = φ x) :
    ψ = freeSuperLift 𝒜 φ h0 h1 :=
  freeSuperGradedAlgHom_ext fun x ↦ (hψ x).trans (freeSuperLift_ι 𝒜 φ h0 h1 x).symm

/-- Existence and uniqueness of the $\mathbb{Z}_2$-graded `F`-algebra homomorphism extending a
parity-preserving valuation `φ : ℕ ⊕ ℕ → A`. -/
theorem existsUnique_freeSuperGradedAlgHom (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (φ : ℕ ⊕ ℕ → A) (h0 : ∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) (h1 : ∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) :
    ∃! ψ : freeSuperGrading F →ₐᵍ[F] 𝒜, ∀ x : ℕ ⊕ ℕ, ψ (FreeAlgebra.ι F x) = φ x :=
  ⟨freeSuperLift 𝒜 φ h0 h1, freeSuperLift_ι 𝒜 φ h0 h1,
    fun _ hψ ↦ freeSuperLift_unique 𝒜 φ h0 h1 hψ⟩

end UniversalProperty

section GradedIdentitiesAndT2Ideals

variable {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

/-- A polynomial `f : FreeAlgebra F (ℕ ⊕ ℕ)` is a **$\mathbb{Z}_2$-graded polynomial identity** of
`(A, 𝒜)` if `FreeAlgebra.lift F φ f = 0` for every substitution `φ : ℕ ⊕ ℕ → A` sending even
variables into `𝒜 0` and odd variables into `𝒜 1`. -/
@[expose] def IsZ2GradedIdentity (𝒜 : ZMod 2 → Submodule F A) (f : FreeAlgebra F (ℕ ⊕ ℕ)) : Prop :=
  ∀ φ : ℕ ⊕ ℕ → A,
    (∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) →
    (∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) →
    FreeAlgebra.lift F φ f = 0

/-- Definitional unfolding of `IsZ2GradedIdentity`. -/
theorem isZ2GradedIdentity_def (𝒜 : ZMod 2 → Submodule F A) (f : FreeAlgebra F (ℕ ⊕ ℕ)) :
    IsZ2GradedIdentity 𝒜 f =
      ∀ φ : ℕ ⊕ ℕ → A,
        (∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) →
        (∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) →
        FreeAlgebra.lift F φ f = 0 := rfl

@[grind =]
theorem isZ2GradedIdentity_iff {𝒜 : ZMod 2 → Submodule F A} {f : FreeAlgebra F (ℕ ⊕ ℕ)} :
    IsZ2GradedIdentity 𝒜 f ↔
      ∀ φ : ℕ ⊕ ℕ → A,
        (∀ y : ℕ, φ (Sum.inl y) ∈ 𝒜 0) →
        (∀ z : ℕ, φ (Sum.inr z) ∈ 𝒜 1) →
        FreeAlgebra.lift F φ f = 0 := Iff.rfl

/-- Characterization of `IsZ2GradedIdentity 𝒜 f` as vanishing under every graded `F`-algebra
homomorphism `freeSuperGrading F →ₐᵍ[F] 𝒜`. -/
theorem isZ2GradedIdentity_iff_forall_gradedAlgHom {𝒜 : ZMod 2 → Submodule F A}
    [GradedAlgebra 𝒜] {f : FreeAlgebra F (ℕ ⊕ ℕ)} :
    IsZ2GradedIdentity 𝒜 f ↔ ∀ ψ : freeSuperGrading F →ₐᵍ[F] 𝒜, ψ f = 0 := by
  refine ⟨fun hf ψ ↦ ?_, fun h φ h0 h1 ↦ h (freeSuperLift 𝒜 φ h0 h1)⟩
  have hcomp : FreeAlgebra.lift F (ψ ∘ FreeAlgebra.ι F) = ψ.toAlgHom :=
    FreeAlgebra.lift_comp_ι ψ.toAlgHom
  change ψ.toAlgHom f = 0
  rw [← hcomp]
  exact hf (ψ ∘ FreeAlgebra.ι F)
    (fun y ↦ GradedFunLike.map_mem ψ (ι_inl_mem_freeSuperGrading_zero y))
    (fun z ↦ GradedFunLike.map_mem ψ (ι_inr_mem_freeSuperGrading_one z))

@[simp]
theorem isZ2GradedIdentity_zero (𝒜 : ZMod 2 → Submodule F A) :
    IsZ2GradedIdentity 𝒜 (0 : FreeAlgebra F (ℕ ⊕ ℕ)) :=
  fun _ _ _ ↦ map_zero _

theorem IsZ2GradedIdentity.add {𝒜 : ZMod 2 → Submodule F A}
    {f g : FreeAlgebra F (ℕ ⊕ ℕ)} (hf : IsZ2GradedIdentity 𝒜 f) (hg : IsZ2GradedIdentity 𝒜 g) :
    IsZ2GradedIdentity 𝒜 (f + g) :=
  fun φ h0 h1 ↦ by rw [map_add, hf φ h0 h1, hg φ h0 h1, add_zero]

theorem IsZ2GradedIdentity.neg {𝒜 : ZMod 2 → Submodule F A}
    {f : FreeAlgebra F (ℕ ⊕ ℕ)} (hf : IsZ2GradedIdentity 𝒜 f) :
    IsZ2GradedIdentity 𝒜 (-f) :=
  fun φ h0 h1 ↦ by rw [map_neg, hf φ h0 h1, neg_zero]

theorem IsZ2GradedIdentity.smul {𝒜 : ZMod 2 → Submodule F A} (r : F)
    {f : FreeAlgebra F (ℕ ⊕ ℕ)} (hf : IsZ2GradedIdentity 𝒜 f) :
    IsZ2GradedIdentity 𝒜 (r • f) :=
  fun φ h0 h1 ↦ by rw [map_smul, hf φ h0 h1, smul_zero]

theorem IsZ2GradedIdentity.mul_left {𝒜 : ZMod 2 → Submodule F A}
    (g : FreeAlgebra F (ℕ ⊕ ℕ)) {f : FreeAlgebra F (ℕ ⊕ ℕ)} (hf : IsZ2GradedIdentity 𝒜 f) :
    IsZ2GradedIdentity 𝒜 (g * f) :=
  fun φ h0 h1 ↦ by rw [map_mul, hf φ h0 h1, mul_zero]

theorem IsZ2GradedIdentity.mul_right {𝒜 : ZMod 2 → Submodule F A}
    {f : FreeAlgebra F (ℕ ⊕ ℕ)} (hf : IsZ2GradedIdentity 𝒜 f) (g : FreeAlgebra F (ℕ ⊕ ℕ)) :
    IsZ2GradedIdentity 𝒜 (f * g) :=
  fun φ h0 h1 ↦ by rw [map_mul, hf φ h0 h1, zero_mul]

/-- The **$T_2$-ideal** $T_2(A)$ of all $\mathbb{Z}_2$-graded polynomial identities of `(A, 𝒜)` in
`FreeAlgebra F (ℕ ⊕ ℕ)`. -/
@[expose] def t2Ideal (𝒜 : ZMod 2 → Submodule F A) : TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ)) :=
  TwoSidedIdeal.mk'
    {f : FreeAlgebra F (ℕ ⊕ ℕ) | IsZ2GradedIdentity 𝒜 f}
    (isZ2GradedIdentity_zero 𝒜)
    (fun hf hg ↦ hf.add hg)
    (fun hf ↦ hf.neg)
    (fun hf ↦ hf.mul_left _)
    (fun hf ↦ hf.mul_right _)

/-- Set-level characterization of `t2Ideal 𝒜`. -/
theorem t2Ideal_def (𝒜 : ZMod 2 → Submodule F A) :
    (t2Ideal 𝒜 : Set (FreeAlgebra F (ℕ ⊕ ℕ))) =
      {f : FreeAlgebra F (ℕ ⊕ ℕ) | IsZ2GradedIdentity 𝒜 f} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

@[simp, grind =]
theorem mem_t2Ideal_iff {𝒜 : ZMod 2 → Submodule F A} {f : FreeAlgebra F (ℕ ⊕ ℕ)} :
    f ∈ t2Ideal 𝒜 ↔ IsZ2GradedIdentity 𝒜 f := by
  simp [t2Ideal]

/-- A two-sided ideal `I` of `FreeAlgebra F (ℕ ⊕ ℕ)` is a **$T_2$-ideal** if it is homogeneous for
`freeSuperGrading F` and invariant under all graded endomorphisms of `freeSuperGrading F`. -/
@[expose] def IsT2Ideal (I : TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ))) : Prop :=
  DirectSum.SetLike.IsHomogeneous (freeSuperGrading F) I ∧
    ∀ σ : freeSuperGrading F →ₐᵍ[F] freeSuperGrading F, ∀ f ∈ I, σ f ∈ I

/-- Definitional unfolding of `IsT2Ideal`. -/
theorem isT2Ideal_def (I : TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ))) :
    IsT2Ideal I =
      (DirectSum.SetLike.IsHomogeneous (freeSuperGrading F) I ∧
        ∀ σ : freeSuperGrading F →ₐᵍ[F] freeSuperGrading F, ∀ f ∈ I, σ f ∈ I) := rfl

/-- The $T_2$-ideal $\langle S \rangle_{T_2}$ generated by a subset `S` of
`FreeAlgebra F (ℕ ⊕ ℕ)`. -/
@[expose]
noncomputable def t2IdealSpan (S : Set (FreeAlgebra F (ℕ ⊕ ℕ))) :
    TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ)) :=
  sInf {I : TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ)) | IsT2Ideal I ∧ S ⊆ I}

/-- Definitional unfolding of `t2IdealSpan`. -/
theorem t2IdealSpan_def (S : Set (FreeAlgebra F (ℕ ⊕ ℕ))) :
    t2IdealSpan S = sInf {I : TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ)) | IsT2Ideal I ∧ S ⊆ I} := rfl

/-- Every generating set `S` is contained in `t2IdealSpan S`. -/
theorem subset_t2IdealSpan (S : Set (FreeAlgebra F (ℕ ⊕ ℕ))) :
    S ⊆ t2IdealSpan S := fun _ hx ↦ by
  rw [SetLike.mem_coe, t2IdealSpan_def, TwoSidedIdeal.mem_sInf]
  exact fun _ hI ↦ hI.2 hx

/-- For any subset `S`, `t2IdealSpan S` is a $T_2$-ideal. -/
theorem isT2Ideal_t2IdealSpan (S : Set (FreeAlgebra F (ℕ ⊕ ℕ))) :
    IsT2Ideal (t2IdealSpan S) := by
  refine ⟨fun d f hf ↦ ?_, fun σ f hf ↦ ?_⟩
  · rw [t2IdealSpan_def, TwoSidedIdeal.mem_sInf] at hf ⊢
    exact fun I hI ↦ hI.1.1 d (hf I hI)
  · rw [t2IdealSpan_def, TwoSidedIdeal.mem_sInf] at hf ⊢
    exact fun I hI ↦ hI.1.2 σ f (hf I hI)

/-- Least-$T_2$-ideal universal property of `t2IdealSpan S`. -/
theorem t2IdealSpan_le_iff {S : Set (FreeAlgebra F (ℕ ⊕ ℕ))}
    {I : TwoSidedIdeal (FreeAlgebra F (ℕ ⊕ ℕ))} (hI : IsT2Ideal I) :
    t2IdealSpan S ≤ I ↔ S ⊆ I :=
  ⟨fun h ↦ (subset_t2IdealSpan S).trans h, fun hS ↦ sInf_le ⟨hI, hS⟩⟩

/-- For any internally `ZMod 2`-graded `F`-algebra `𝒜`, `t2Ideal 𝒜` is homogeneous with respect to
`freeSuperGrading F`. -/
theorem t2Ideal_isHomogeneous {𝒜 : ZMod 2 → Submodule F A} [GradedAlgebra 𝒜] :
    DirectSum.SetLike.IsHomogeneous (freeSuperGrading F) (t2Ideal 𝒜) := by
  intro d f hf
  rw [mem_t2Ideal_iff, isZ2GradedIdentity_iff_forall_gradedAlgHom] at hf ⊢
  intro ψ
  have hmap := map_directSumDecompose (freeSuperGrading F) 𝒜 ψ (x := f) (i := d)
  change ψ (DirectSum.decompose (freeSuperGrading F) f d) = 0
  rw [hmap, hf ψ, DirectSum.decompose_zero]
  rfl

/-- For any internally `ZMod 2`-graded `F`-algebra `𝒜`, `t2Ideal 𝒜` is a $\mathbb{Z}_2$-graded
ideal (`IsZ2GradedIdeal`). -/
theorem isZ2GradedIdeal_t2Ideal {𝒜 : ZMod 2 → Submodule F A} [GradedAlgebra 𝒜] :
    IsZ2GradedIdeal (freeSuperGrading F) (t2Ideal 𝒜) :=
  t2Ideal_isHomogeneous

/-- For any internally `ZMod 2`-graded `F`-algebra `𝒜`, `t2Ideal 𝒜` is invariant under every
graded `F`-algebra endomorphism `σ : freeSuperGrading F →ₐᵍ[F] freeSuperGrading F`. -/
theorem t2Ideal_map_gradedAlgHom_mem {𝒜 : ZMod 2 → Submodule F A} [GradedAlgebra 𝒜]
    (σ : freeSuperGrading F →ₐᵍ[F] freeSuperGrading F) {f : FreeAlgebra F (ℕ ⊕ ℕ)}
    (hf : f ∈ t2Ideal 𝒜) :
    σ f ∈ t2Ideal 𝒜 := by
  rw [mem_t2Ideal_iff, isZ2GradedIdentity_iff_forall_gradedAlgHom] at hf ⊢
  exact fun ψ ↦ hf (ψ.comp σ)

/-- For any internally `ZMod 2`-graded `F`-algebra `𝒜`, `t2Ideal 𝒜` is a $T_2$-ideal. -/
theorem isT2Ideal_t2Ideal {𝒜 : ZMod 2 → Submodule F A} [GradedAlgebra 𝒜] :
    IsT2Ideal (t2Ideal 𝒜) :=
  ⟨t2Ideal_isHomogeneous, fun σ _ hf ↦ t2Ideal_map_gradedAlgHom_mem σ hf⟩

/-- Satisfaction of $\mathbb{Z}_2$-graded polynomial identities is invariant under
`GradedAlgEquiv`. -/
theorem isZ2GradedIdentity_iff_of_gradedAlgEquiv
    {𝒜 : ZMod 2 → Submodule F A} {ℬ : ZMod 2 → Submodule F B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : 𝒜 ≃ₐᵍ[F] ℬ) {f : FreeAlgebra F (ℕ ⊕ ℕ)} :
    IsZ2GradedIdentity 𝒜 f ↔ IsZ2GradedIdentity ℬ f := by
  rw [isZ2GradedIdentity_iff_forall_gradedAlgHom, isZ2GradedIdentity_iff_forall_gradedAlgHom]
  refine ⟨fun h𝒜 ψB ↦ ?_, fun hℬ ψA ↦ ?_⟩
  · apply (GradedAlgEquiv.symm e).injective
    rw [map_zero]
    exact h𝒜 ((GradedAlgEquiv.symm e).toGradedAlgHom.comp ψB)
  · apply e.injective
    rw [map_zero]
    exact hℬ (e.toGradedAlgHom.comp ψA)

/-- Two $\mathbb{Z}_2$-isomorphic `F`-superalgebras (`𝒜 ≃ₐᵍ[F] ℬ`) have identical $T_2$-ideals
`t2Ideal 𝒜 = t2Ideal ℬ`. -/
theorem t2Ideal_eq_of_gradedAlgEquiv
    {𝒜 : ZMod 2 → Submodule F A} {ℬ : ZMod 2 → Submodule F B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : 𝒜 ≃ₐᵍ[F] ℬ) :
    t2Ideal 𝒜 = t2Ideal ℬ := by
  ext f
  simp [isZ2GradedIdentity_iff_of_gradedAlgEquiv e]

end GradedIdentitiesAndT2Ideals

end FreeSuperalgebra

end Papers.arxiv_2508_15628
