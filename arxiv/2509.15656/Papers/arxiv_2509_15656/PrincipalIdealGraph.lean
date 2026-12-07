module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Principal Ideal Graphs and Skeletal Quotient Graphs of Semigroups

Formalizes Section 3 (`\label{sec:pig}`, lines 84–110) and the skeletal quotient graph definitions
of Subsection 4.1 (lines 222–229) of `main.tex` (C S Preenu,
R S Indu, and Sijo George, "On the structure and skeletals of principal ideal graphs of inverse
semigroups", arXiv:2509.15656).

## Main declarations

- `Papers.arxiv_2509_15656.nonzeroSet`, `Papers.arxiv_2509_15656.Nonzero`,
  `Papers.arxiv_2509_15656.isZeroElem_iff_eq_zero`,
  `Papers.arxiv_2509_15656.nonzeroEquivNeZero`,
  `Papers.arxiv_2509_15656.nonzeroEquivOfNoZero`,
  `Papers.arxiv_2509_15656.isZeroElem_star_iff`,
  `Papers.arxiv_2509_15656.mulEquiv_isZeroElem_iff`: nonzero element carrier and zero-element
  equivalences.
- `Papers.arxiv_2509_15656.mPiGL`, `Papers.arxiv_2509_15656.mPiGR`,
  `Papers.arxiv_2509_15656.mPiGL_adj`, `Papers.arxiv_2509_15656.mPiGR_adj`,
  `Papers.arxiv_2509_15656.mPiGL_adj_iff_ne_zero`,
  `Papers.arxiv_2509_15656.mPiGR_adj_iff_ne_zero`,
  `Papers.arxiv_2509_15656.instDecidableRelMPiGLAdj`,
  `Papers.arxiv_2509_15656.instDecidableRelMPiGRAdj`,
  `Papers.arxiv_2509_15656.mPiGLIsoOfMulEquiv`,
  `Papers.arxiv_2509_15656.mPiGRIsoOfMulEquiv`: principal left and right ideal graphs.
- `Papers.arxiv_2509_15656.mPiGL_adj_of_greenL`,
  `Papers.arxiv_2509_15656.mPiGR_adj_of_greenR`,
  `Papers.arxiv_2509_15656.mPiGL_preconnected_of_monoid`,
  `Papers.arxiv_2509_15656.mPiGL_connected_of_monoid`,
  `Papers.arxiv_2509_15656.mPiGR_preconnected_of_monoid`,
  `Papers.arxiv_2509_15656.mPiGR_connected_of_monoid`: Green-class adjacency and connectedness
  for monoids.
- `Papers.arxiv_2509_15656.isZeroElem_withZero_coe`,
  `Papers.arxiv_2509_15656.mPiGL_withZero_leftZeroSemigroup_eq_top`,
  `Papers.arxiv_2509_15656.mPiGL_withZero_leftZeroSemigroup_connected`,
  `Papers.arxiv_2509_15656.not_exists_identity_withZero_leftZeroSemigroup`,
  `Papers.arxiv_2509_15656.isEmpty_mulEquiv_monoid_withZero_leftZeroSemigroup`,
  `Papers.arxiv_2509_15656.exists_connected_mPiGL_not_monoid`: converse counterexample on
  `WithZero (LeftZeroSemigroup α)`.
- `Papers.arxiv_2509_15656.mPiGLIsoMPiGR`: isomorphism $\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g
  \mathbf{mPiG}_{\mathcal{R}}(S)$ for involution semigroups.
- `Papers.arxiv_2509_15656.greenLSetoidNonzero`,
  `Papers.arxiv_2509_15656.NonzeroGreenLClass`, `Papers.arxiv_2509_15656.smPiGL`,
  `Papers.arxiv_2509_15656.greenRSetoidNonzero`,
  `Papers.arxiv_2509_15656.NonzeroGreenRClass`, `Papers.arxiv_2509_15656.smPiGR`,
  `Papers.arxiv_2509_15656.smPiGLIsoOfMulEquiv`,
  `Papers.arxiv_2509_15656.smPiGRIsoOfMulEquiv`,
  `Papers.arxiv_2509_15656.smPiGLIsoSMPiGR`: skeletal quotient graphs of Subsection 4.1.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`):
  - Section `\label{sec:pig}` (lines 84–110):
    - Definition of $\mathbf{mPiG}_{\mathcal{L}}(S)$ and $\mathbf{mPiG}_{\mathcal{R}}(S)$:
      `nonzeroSet`, `Nonzero`, `mPiGL`, `mPiGR`
    - Theorem 3.1(1)–(3) (`\label{one,two,three}`): `mPiGL_adj_of_greenL`, `mPiGR_adj_of_greenR`,
      `mPiGL_preconnected_of_monoid`, `mPiGL_connected_of_monoid`,
      `mPiGR_preconnected_of_monoid`, `mPiGR_connected_of_monoid`,
      `mPiGL_withZero_leftZeroSemigroup_eq_top`,
      `mPiGL_withZero_leftZeroSemigroup_connected`,
      `not_exists_identity_withZero_leftZeroSemigroup`,
      `isEmpty_mulEquiv_monoid_withZero_leftZeroSemigroup`,
      `exists_connected_mPiGL_not_monoid`
    - Theorem 3.2: `mPiGLIsoMPiGR`
  - Subsection 4.1 (lines 222–229):
    - Definition of $\mathbf{smPiG}_{\mathcal{L}}(S)$ and $\mathbf{smPiG}_{\mathcal{R}}(S)$:
      `greenLSetoidNonzero`, `NonzeroGreenLClass`, `smPiGL`,
      `greenRSetoidNonzero`, `NonzeroGreenRClass`, `smPiGR`, `smPiGLIsoSMPiGR`
-/

public section

namespace Papers.arxiv_2509_15656

open Semigroup

/-! ### 1. Nonzero Element Carrier and Zero-Element Equivalences -/

section NonzeroElements

/-- The set of non-zero (non-absorbing) elements $\{x \in S \mid \neg \mathrm{IsZeroElem}(x)\}$
of a semigroup $S$. -/
def nonzeroSet (S : Type*) [Semigroup S] : Set S := {x | ¬ IsZeroElem x}

/-- Definitional unfolding of `nonzeroSet`. -/
lemma nonzeroSet_def (S : Type*) [Semigroup S] : nonzeroSet S = {x | ¬ IsZeroElem x} := by rfl

@[simp, grind =] theorem mem_nonzeroSet_iff {S : Type*} [Semigroup S] {x : S} :
    x ∈ nonzeroSet S ↔ ¬ IsZeroElem x := by rfl

/-- The subtype of non-zero (non-absorbing) elements of a semigroup $S$. -/
abbrev Nonzero (S : Type*) [Semigroup S] : Type _ := {x : S // ¬ IsZeroElem x}

/-- In a `SemigroupWithZero`, `Semigroup.IsZeroElem x` is equivalent to `x = 0`. -/
theorem isZeroElem_iff_eq_zero {S : Type*} [SemigroupWithZero S] {x : S} :
    IsZeroElem x ↔ x = 0 :=
  ⟨fun h ↦ (h 0).1.symm.trans (mul_zero x), fun h ↦ h ▸ fun y ↦ ⟨zero_mul y, mul_zero y⟩⟩

/-- Equivalence between `Nonzero S` and `{x : S // x ≠ 0}` for a `SemigroupWithZero`. -/
def nonzeroEquivNeZero (S : Type*) [SemigroupWithZero S] : Nonzero S ≃ {x : S // x ≠ 0} where
  toFun x := ⟨x.1, mt isZeroElem_iff_eq_zero.mpr x.2⟩
  invFun x := ⟨x.1, mt isZeroElem_iff_eq_zero.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem nonzeroEquivNeZero_apply {S : Type*} [SemigroupWithZero S] (x : Nonzero S) :
    (nonzeroEquivNeZero S x : S) = x.1 := by rfl

@[simp] theorem nonzeroEquivNeZero_symm_apply {S : Type*} [SemigroupWithZero S]
    (x : {x : S // x ≠ 0}) : ((nonzeroEquivNeZero S).symm x : S) = x.1 := by rfl

/-- Equivalence between `Nonzero S` and `S` when $S$ has no two-sided absorbing zero. -/
def nonzeroEquivOfNoZero {S : Type*} [Semigroup S] (h : ∀ z : S, ¬ IsZeroElem z) :
    Nonzero S ≃ S where
  toFun x := x.1
  invFun x := ⟨x, h x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem nonzeroEquivOfNoZero_apply {S : Type*} [Semigroup S]
    (h : ∀ z : S, ¬ IsZeroElem z) (x : Nonzero S) : nonzeroEquivOfNoZero h x = x.1 := by rfl

@[simp] theorem nonzeroEquivOfNoZero_symm_apply {S : Type*} [Semigroup S]
    (h : ∀ z : S, ¬ IsZeroElem z) (x : S) :
    ((nonzeroEquivOfNoZero h).symm x : S) = x := by rfl

private lemma isZeroElem_star {S : Type*} [Semigroup S] [StarMul S] {x : S}
    (hx : IsZeroElem x) : IsZeroElem (star x) := fun y ↦
  ⟨by calc star x * y = star x * star (star y) := by rw [star_star]
      _ = star (star y * x) := (star_mul _ _).symm
      _ = star x := by rw [(hx (star y)).2],
   by calc y * star x = star (star y) * star x := by rw [star_star]
      _ = star (x * star y) := (star_mul _ _).symm
      _ = star x := by rw [(hx (star y)).1]⟩

/-- In a `StarMul` semigroup, `star x` is an absorbing zero iff `x` is an absorbing zero. -/
theorem isZeroElem_star_iff {S : Type*} [Semigroup S] [StarMul S] {x : S} :
    IsZeroElem (star x) ↔ IsZeroElem x :=
  ⟨fun h ↦ star_star x ▸ isZeroElem_star h, isZeroElem_star⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsZeroElem`. -/
theorem mulEquiv_isZeroElem_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {x : S} : IsZeroElem (e x) ↔ IsZeroElem x := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have h1 := (h (e y)).1
    have h2 := (h (e y)).2
    rw [← map_mul] at h1 h2
    exact ⟨e.injective h1, e.injective h2⟩
  · have h1 := congrArg e (h (e.symm y)).1
    have h2 := congrArg e (h (e.symm y)).2
    rw [map_mul, e.apply_symm_apply] at h1 h2
    exact ⟨h1, h2⟩

end NonzeroElements

section GreenHelpers

/-- Characterization of `Semigroup.GreenLLE` directly in $S$ without `WithOne S`. -/
theorem greenLLE_iff_eq_or_exists_mul {S : Type*} [Semigroup S] {a b : S} :
    GreenLLE a b ↔ a = b ∨ ∃ u : S, u * b = a :=
  ⟨fun h ↦ by
    obtain ⟨u, hu⟩ := greenLLE_iff.mp h
    cases u using WithOne.cases_on with
    | one => exact Or.inl (WithOne.coe_inj.mp ((one_mul _).symm.trans hu)).symm
    | coe s => exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul s b).trans hu)⟩,
   fun h ↦ h.elim (fun heq ↦ heq ▸ GreenLLE.refl b) fun ⟨u, hu⟩ ↦ hu ▸ greenLLE_mul_left u b⟩

/-- Characterization of `Semigroup.GreenRLE` directly in $S$ without `WithOne S`. -/
theorem greenRLE_iff_eq_or_exists_mul {S : Type*} [Semigroup S] {a b : S} :
    GreenRLE a b ↔ a = b ∨ ∃ u : S, b * u = a :=
  ⟨fun h ↦ by
    obtain ⟨u, hu⟩ := greenRLE_iff.mp h
    cases u using WithOne.cases_on with
    | one => exact Or.inl (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)).symm
    | coe s => exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul b s).trans hu)⟩,
   fun h ↦ h.elim (fun heq ↦ heq ▸ GreenRLE.refl b) fun ⟨u, hu⟩ ↦ hu ▸ greenRLE_mul_right b u⟩

/-- In a `StarMul` semigroup, $a^* \le_{\mathcal{R}} b^*$ iff $a \le_{\mathcal{L}} b$. -/
theorem greenRLE_star_iff {S : Type*} [Semigroup S] [StarMul S] {a b : S} :
    GreenRLE (star a) (star b) ↔ GreenLLE a b :=
  greenLLE_op_iff_greenRLE.symm.trans (starMulEquiv (R := S)).greenLLE_iff

/-- In a `StarMul` semigroup, $a^* \mathrel{\mathcal{R}} b^*$ iff $a \mathrel{\mathcal{L}} b$. -/
theorem greenR_star_iff {S : Type*} [Semigroup S] [StarMul S] {a b : S} :
    GreenR (star a) (star b) ↔ GreenL a b :=
  greenL_op_iff_greenR.symm.trans (starMulEquiv (R := S)).greenL_iff

private lemma mem_rightPrincipalIdeal_star_iff {S : Type*} [Semigroup S] [StarMul S]
    {a c : S} : star c ∈ rightPrincipalIdeal (star a) ↔ c ∈ leftPrincipalIdeal a := by
  simp only [mem_rightPrincipalIdeal_iff, mem_leftPrincipalIdeal_iff, greenRLE_star_iff]

end GreenHelpers

/-! ### 2. Principal Ideal Graphs (`mPiGL`, `mPiGR`) — Section 3 -/

section PrincipalIdealGraphs

/-- The modified principal left ideal graph $\mathbf{mPiG}_{\mathcal{L}}(S)$ of a semigroup $S$:
vertices are the non-zero elements of $S$, and distinct $a, b$ are adjacent iff
$S^1 a \cap S^1 b$ contains a non-zero element. -/
def mPiGL (S : Type*) [Semigroup S] : SimpleGraph (Nonzero S) where
  Adj a b := a ≠ b ∧
    ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1
  symm := ⟨fun _ _ ⟨hne, c, hc, hca, hcb⟩ ↦ ⟨hne.symm, c, hc, hcb, hca⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `mPiGL`. -/
lemma mPiGL_def (S : Type*) [Semigroup S] :
    mPiGL S =
      { Adj := fun a b ↦ a ≠ b ∧
          ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1
        symm := ⟨fun _ _ ⟨hne, c, hc, hca, hcb⟩ ↦ ⟨hne.symm, c, hc, hcb, hca⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem mPiGL_adj {S : Type*} [Semigroup S] {a b : Nonzero S} :
    (mPiGL S).Adj a b ↔ a ≠ b ∧
      ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1 := by
  rfl

/-- Characterization of adjacency in `mPiGL S` for a `SemigroupWithZero`. -/
theorem mPiGL_adj_iff_ne_zero {S : Type*} [SemigroupWithZero S] {a b : Nonzero S} :
    (mPiGL S).Adj a b ↔ a ≠ b ∧
      ∃ c : S, c ≠ 0 ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1 := by
  simp only [mPiGL_adj, isZeroElem_iff_eq_zero]

/-- Decidable adjacency on `mPiGL S` for finite semigroups with decidable equality. -/
instance instDecidableRelMPiGLAdj {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] :
    DecidableRel (mPiGL S).Adj := fun a b ↦
  let _ : DecidablePred (IsZeroElem (S := S)) := fun x ↦ decidable_of_iff _ isZeroElem_iff.symm
  let _ : ∀ x y : S, Decidable (GreenLLE x y) := fun x y ↦
    decidable_of_iff _ greenLLE_iff_eq_or_exists_mul.symm
  decidable_of_iff
    (a ≠ b ∧ ∃ c : S, ¬ IsZeroElem c ∧ GreenLLE c a.1 ∧ GreenLLE c b.1)
    (by simp only [mPiGL_adj, mem_leftPrincipalIdeal_iff])

/-- The modified principal right ideal graph $\mathbf{mPiG}_{\mathcal{R}}(S)$ of a semigroup $S$:
vertices are the non-zero elements of $S$, and distinct $a, b$ are adjacent iff
$a S^1 \cap b S^1$ contains a non-zero element. -/
def mPiGR (S : Type*) [Semigroup S] : SimpleGraph (Nonzero S) where
  Adj a b := a ≠ b ∧
    ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1
  symm := ⟨fun _ _ ⟨hne, c, hc, hca, hcb⟩ ↦ ⟨hne.symm, c, hc, hcb, hca⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `mPiGR`. -/
lemma mPiGR_def (S : Type*) [Semigroup S] :
    mPiGR S =
      { Adj := fun a b ↦ a ≠ b ∧
          ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1
        symm := ⟨fun _ _ ⟨hne, c, hc, hca, hcb⟩ ↦ ⟨hne.symm, c, hc, hcb, hca⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem mPiGR_adj {S : Type*} [Semigroup S] {a b : Nonzero S} :
    (mPiGR S).Adj a b ↔ a ≠ b ∧
      ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1 := by
  rfl

/-- Characterization of adjacency in `mPiGR S` for a `SemigroupWithZero`. -/
theorem mPiGR_adj_iff_ne_zero {S : Type*} [SemigroupWithZero S] {a b : Nonzero S} :
    (mPiGR S).Adj a b ↔ a ≠ b ∧
      ∃ c : S, c ≠ 0 ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1 := by
  simp only [mPiGR_adj, isZeroElem_iff_eq_zero]

/-- Decidable adjacency on `mPiGR S` for finite semigroups with decidable equality. -/
instance instDecidableRelMPiGRAdj {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] :
    DecidableRel (mPiGR S).Adj := fun a b ↦
  let _ : DecidablePred (IsZeroElem (S := S)) := fun x ↦ decidable_of_iff _ isZeroElem_iff.symm
  let _ : ∀ x y : S, Decidable (GreenRLE x y) := fun x y ↦
    decidable_of_iff _ greenRLE_iff_eq_or_exists_mul.symm
  decidable_of_iff
    (a ≠ b ∧ ∃ c : S, ¬ IsZeroElem c ∧ GreenRLE c a.1 ∧ GreenRLE c b.1)
    (by simp only [mPiGR_adj, mem_rightPrincipalIdeal_iff])

/-- A multiplicative equivalence $e : S \simeq^* T$ induces a graph isomorphism
$\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g \mathbf{mPiG}_{\mathcal{L}}(T)$. -/
def mPiGLIsoOfMulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    mPiGL S ≃g mPiGL T where
  toFun a := ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩
  invFun b := ⟨e.symm b.1, mt (mulEquiv_isZeroElem_iff e.symm).mp b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_rel_iff' {a₁ a₂} := by
    simp only [mPiGL_adj, Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ e.surjective.exists.trans <| exists_congr fun c ↦ ?_
    simp only [mulEquiv_isZeroElem_iff e, mem_leftPrincipalIdeal_iff, e.greenLLE_iff]

@[simp] theorem mPiGLIsoOfMulEquiv_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : Nonzero S) : (mPiGLIsoOfMulEquiv e a).1 = e a.1 := by rfl

@[simp] theorem mPiGLIsoOfMulEquiv_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : Nonzero T) : ((mPiGLIsoOfMulEquiv e).symm b).1 = e.symm b.1 := by rfl

/-- A multiplicative equivalence $e : S \simeq^* T$ induces a graph isomorphism
$\mathbf{mPiG}_{\mathcal{R}}(S) \simeq_g \mathbf{mPiG}_{\mathcal{R}}(T)$. -/
def mPiGRIsoOfMulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    mPiGR S ≃g mPiGR T where
  toFun a := ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩
  invFun b := ⟨e.symm b.1, mt (mulEquiv_isZeroElem_iff e.symm).mp b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_rel_iff' {a₁ a₂} := by
    simp only [mPiGR_adj, Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ e.surjective.exists.trans <| exists_congr fun c ↦ ?_
    simp only [mulEquiv_isZeroElem_iff e, mem_rightPrincipalIdeal_iff, e.greenRLE_iff]

@[simp] theorem mPiGRIsoOfMulEquiv_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : Nonzero S) : (mPiGRIsoOfMulEquiv e a).1 = e a.1 := by rfl

@[simp] theorem mPiGRIsoOfMulEquiv_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : Nonzero T) : ((mPiGRIsoOfMulEquiv e).symm b).1 = e.symm b.1 := by rfl

end PrincipalIdealGraphs

/-! ### 3. Section 3 Theorems -/

section Section3Theorems

/-- Distinct $\mathcal{L}$-related non-zero elements are adjacent in
$\mathbf{mPiG}_{\mathcal{L}}(S)$. -/
theorem mPiGL_adj_of_greenL {S : Type*} [Semigroup S] {a b : Nonzero S}
    (hne : a ≠ b) (h : GreenL a.1 b.1) : (mPiGL S).Adj a b :=
  ⟨hne, a.1, a.2, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl a.1),
    mem_leftPrincipalIdeal_iff.mpr h.1⟩

/-- Distinct $\mathcal{R}$-related non-zero elements are adjacent in
$\mathbf{mPiG}_{\mathcal{R}}(S)$. -/
theorem mPiGR_adj_of_greenR {S : Type*} [Semigroup S] {a b : Nonzero S}
    (hne : a ≠ b) (h : GreenR a.1 b.1) : (mPiGR S).Adj a b :=
  ⟨hne, a.1, a.2, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl a.1),
    mem_rightPrincipalIdeal_iff.mpr h.1⟩

private lemma not_isZeroElem_one (M : Type*) [Monoid M] [Nontrivial M] :
    ¬ IsZeroElem (1 : M) := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (((one_mul x).symm.trans (h x).1).trans ((h y).1.symm.trans (one_mul y)))

private lemma nontrivial_of_nonempty_nonzero {S : Type*} [Semigroup S] (a : Nonzero S) :
    Nontrivial S := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact a.2 fun x ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- For any monoid $M$, $\mathbf{mPiG}_{\mathcal{L}}(M)$ is preconnected. -/
theorem mPiGL_preconnected_of_monoid (M : Type*) [Monoid M] : (mPiGL M).Preconnected := by
  intro a b
  have hnt : Nontrivial M := nontrivial_of_nonempty_nonzero a
  let e : Nonzero M := ⟨1, not_isZeroElem_one M⟩
  have hreach : ∀ x : Nonzero M, (mPiGL M).Reachable x e := fun x ↦ by
    by_cases hxe : x = e
    · rw [hxe]
    · exact SimpleGraph.Adj.reachable ⟨hxe, x.1, x.2,
        mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl x.1),
        mem_leftPrincipalIdeal_iff.mpr (greenLLE_monoid_iff.mpr ⟨x.1, mul_one x.1⟩)⟩
  exact (hreach a).trans (hreach b).symm

/-- For any nontrivial monoid $M$, $\mathbf{mPiG}_{\mathcal{L}}(M)$ is connected. -/
theorem mPiGL_connected_of_monoid (M : Type*) [Monoid M] [Nontrivial M] :
    (mPiGL M).Connected :=
  { preconnected := mPiGL_preconnected_of_monoid M
    nonempty := ⟨⟨1, not_isZeroElem_one M⟩⟩ }

/-- For any monoid $M$, $\mathbf{mPiG}_{\mathcal{R}}(M)$ is preconnected. -/
theorem mPiGR_preconnected_of_monoid (M : Type*) [Monoid M] : (mPiGR M).Preconnected := by
  intro a b
  have hnt : Nontrivial M := nontrivial_of_nonempty_nonzero a
  let e : Nonzero M := ⟨1, not_isZeroElem_one M⟩
  have hreach : ∀ x : Nonzero M, (mPiGR M).Reachable x e := fun x ↦ by
    by_cases hxe : x = e
    · rw [hxe]
    · exact SimpleGraph.Adj.reachable ⟨hxe, x.1, x.2,
        mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl x.1),
        mem_rightPrincipalIdeal_iff.mpr (greenRLE_monoid_iff.mpr ⟨x.1, one_mul x.1⟩)⟩
  exact (hreach a).trans (hreach b).symm

/-- For any nontrivial monoid $M$, $\mathbf{mPiG}_{\mathcal{R}}(M)$ is connected. -/
theorem mPiGR_connected_of_monoid (M : Type*) [Monoid M] [Nontrivial M] :
    (mPiGR M).Connected :=
  { preconnected := mPiGR_preconnected_of_monoid M
    nonempty := ⟨⟨1, not_isZeroElem_one M⟩⟩ }

/-- Every element of a semigroup $\alpha$ remains non-zero in `WithZero α`. -/
theorem isZeroElem_withZero_coe {α : Type*} [Semigroup α] (a : α) :
    ¬ IsZeroElem (a : WithZero α) := by
  rw [isZeroElem_iff_eq_zero]
  exact WithZero.coe_ne_zero

/-- Adjoining `0` to a left-zero semigroup produces a complete principal left ideal graph. -/
theorem mPiGL_withZero_leftZeroSemigroup_eq_top (α : Type*) :
    mPiGL (WithZero (LeftZeroSemigroup α)) = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro a b hab
  have ha0 : a.1 ≠ 0 := mt isZeroElem_iff_eq_zero.mpr a.2
  have hb0 : b.1 ≠ 0 := mt isZeroElem_iff_eq_zero.mpr b.2
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.mp hb0
  refine ⟨hab, a.1, a.2, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl a.1), ?_⟩
  rw [mem_leftPrincipalIdeal_iff, ← hx, ← hy]
  exact greenLLE_iff_eq_or_exists_mul.mpr (Or.inr ⟨(x : WithZero (LeftZeroSemigroup α)), by
    rw [← WithZero.coe_mul, LeftZeroSemigroup.mul_eq]⟩)

/-- For any nonempty type $\alpha$,
$\mathbf{mPiG}_{\mathcal{L}}((\mathrm{LeftZeroSemigroup}\;\alpha)^0)$ is connected. -/
theorem mPiGL_withZero_leftZeroSemigroup_connected (α : Type*) [Nonempty α] :
    (mPiGL (WithZero (LeftZeroSemigroup α))).Connected := by
  rw [mPiGL_withZero_leftZeroSemigroup_eq_top α]
  let : Nonempty (Nonzero (WithZero (LeftZeroSemigroup α))) :=
    ⟨⟨((⟨Classical.arbitrary α⟩ : LeftZeroSemigroup α) : WithZero (LeftZeroSemigroup α)),
      isZeroElem_withZero_coe _⟩⟩
  exact SimpleGraph.connected_top

/-- When $|\alpha| \ge 2$, `WithZero (LeftZeroSemigroup α)` has no two-sided identity element. -/
theorem not_exists_identity_withZero_leftZeroSemigroup {α : Type*} [Nontrivial α] :
    ¬ ∃ e : WithZero (LeftZeroSemigroup α), ∀ x, e * x = x ∧ x * e = x := by
  rintro ⟨e, he⟩
  cases e using WithZero.recZeroCoe with
  | zero =>
    obtain ⟨a⟩ := ‹Nontrivial α›.to_nonempty
    let s : LeftZeroSemigroup α := ⟨a⟩
    have h0 := (he (s : WithZero (LeftZeroSemigroup α))).1
    rw [zero_mul] at h0
    exact WithZero.zero_ne_coe h0
  | coe x =>
    obtain ⟨y, hy⟩ := exists_ne x
    have hxy := (he (y : WithZero (LeftZeroSemigroup α))).1
    rw [← WithZero.coe_mul, LeftZeroSemigroup.mul_eq, WithZero.coe_inj] at hxy
    exact hy hxy.symm

/-- When $|\alpha| \ge 2$, `WithZero (LeftZeroSemigroup α)` is not multiplicatively equivalent to
any monoid. -/
theorem isEmpty_mulEquiv_monoid_withZero_leftZeroSemigroup {α : Type*} [Nontrivial α]
    (M : Type*) [Monoid M] : IsEmpty (WithZero (LeftZeroSemigroup α) ≃* M) :=
  ⟨fun φ ↦ not_exists_identity_withZero_leftZeroSemigroup ⟨φ.symm 1, fun x ↦
    ⟨by calc φ.symm 1 * x = φ.symm 1 * φ.symm (φ x) := by rw [φ.symm_apply_apply]
        _ = φ.symm (1 * φ x) := (map_mul φ.symm _ _).symm
        _ = x := by rw [one_mul, φ.symm_apply_apply],
     by calc x * φ.symm 1 = φ.symm (φ x) * φ.symm 1 := by rw [φ.symm_apply_apply]
        _ = φ.symm (φ x * 1) := (map_mul φ.symm _ _).symm
        _ = x := by rw [mul_one, φ.symm_apply_apply]⟩⟩⟩

/-- Counterexample to the converse of monoid connectedness: `WithZero (LeftZeroSemigroup Bool)`
has a connected principal left ideal graph yet admits no two-sided identity and is isomorphic to
no monoid. -/
theorem exists_connected_mPiGL_not_monoid.{u} :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ (mPiGL S).Connected ∧
      (¬ ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) ∧
      ∀ (M : Type u) [Monoid M], IsEmpty (S ≃* M) :=
  ⟨WithZero (LeftZeroSemigroup Bool), inferInstance, inferInstance,
    mPiGL_withZero_leftZeroSemigroup_connected Bool,
    not_exists_identity_withZero_leftZeroSemigroup,
    fun M _ ↦ isEmpty_mulEquiv_monoid_withZero_leftZeroSemigroup M⟩

/-- Involution theorem: for any semigroup $S$ with an involution $*$,
$\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g \mathbf{mPiG}_{\mathcal{R}}(S)$ via $a \mapsto a^*$. -/
def mPiGLIsoMPiGR (S : Type*) [Semigroup S] [StarMul S] : mPiGL S ≃g mPiGR S where
  toFun a := ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩
  invFun a := ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩
  left_inv a := Subtype.ext (star_star a.1)
  right_inv a := Subtype.ext (star_star a.1)
  map_rel_iff' {a b} := by
    simp only [mPiGR_adj, mPiGL_adj, Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff, star_inj]
    refine and_congr_right fun _ ↦
      star_involutive.surjective.exists.trans <| exists_congr fun c ↦ ?_
    simp only [isZeroElem_star_iff, mem_rightPrincipalIdeal_star_iff]

@[simp] theorem mPiGLIsoMPiGR_apply {S : Type*} [Semigroup S] [StarMul S] (a : Nonzero S) :
    (mPiGLIsoMPiGR S a).1 = star a.1 := by rfl

@[simp] theorem mPiGLIsoMPiGR_symm_apply {S : Type*} [Semigroup S] [StarMul S] (a : Nonzero S) :
    ((mPiGLIsoMPiGR S).symm a).1 = star a.1 := by rfl

end Section3Theorems

/-! ### 4. Skeletal Quotient Graphs (`smPiGL`, `smPiGR`) — Subsection 4.1 Definitions -/

section SkeletalQuotientGraphs

/-- Setoid on `Nonzero S` induced by Green's $\mathcal{L}$-relation. -/
def greenLSetoidNonzero (S : Type*) [Semigroup S] : Setoid (Nonzero S) where
  r a b := GreenL a.1 b.1
  iseqv := ⟨fun a ↦ GreenL.refl a.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =] theorem greenLSetoidNonzero_r {S : Type*} [Semigroup S] {a b : Nonzero S} :
    (greenLSetoidNonzero S).r a b ↔ GreenL a.1 b.1 := by rfl

/-- Quotient type of $\mathcal{L}$-classes of non-zero elements of $S$. -/
abbrev NonzeroGreenLClass (S : Type*) [Semigroup S] : Type _ :=
  Quotient (greenLSetoidNonzero S)

/-- The skeletal principal left ideal graph $\mathbf{smPiG}_{\mathcal{L}}(S)$ on the
$\mathcal{L}$-classes of non-zero elements of $S$. -/
def smPiGL (S : Type*) [Semigroup S] : SimpleGraph (NonzeroGreenLClass S) where
  Adj u v := u ≠ v ∧ Quotient.liftOn₂ u v
    (fun a b : Nonzero S ↦
      ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1)
    (fun _ _ _ _ ha hb ↦ by
      rw [greenL_iff_leftPrincipalIdeal_eq.mp ha, greenL_iff_leftPrincipalIdeal_eq.mp hb])
  symm := ⟨fun u v ↦ Quotient.inductionOn₂ u v fun _ _ h ↦ by
    rcases h with ⟨hne, c, hc, hca, hcb⟩
    exact ⟨hne.symm, c, hc, hcb, hca⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `smPiGL`. -/
lemma smPiGL_def (S : Type*) [Semigroup S] :
    smPiGL S =
      { Adj := fun u v ↦ u ≠ v ∧ Quotient.liftOn₂ u v
          (fun a b : Nonzero S ↦
            ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1)
          (fun _ _ _ _ ha hb ↦ by
            rw [greenL_iff_leftPrincipalIdeal_eq.mp ha, greenL_iff_leftPrincipalIdeal_eq.mp hb])
        symm := ⟨fun u v ↦ Quotient.inductionOn₂ u v fun _ _ h ↦ by
          rcases h with ⟨hne, c, hc, hca, hcb⟩
          exact ⟨hne.symm, c, hc, hcb, hca⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem smPiGL_adj_mk_iff {S : Type*} [Semigroup S] {a b : Nonzero S} :
    (smPiGL S).Adj (Quotient.mk (greenLSetoidNonzero S) a)
        (Quotient.mk (greenLSetoidNonzero S) b) ↔
      ¬ GreenL a.1 b.1 ∧
        ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1 := by
  exact and_congr (not_congr Quotient.eq) Iff.rfl

/-- Quotient-lifted characterization of adjacency in `smPiGL S`. -/
theorem smPiGL_adj_iff_lift {S : Type*} [Semigroup S] {u v : NonzeroGreenLClass S} :
    (smPiGL S).Adj u v ↔ u ≠ v ∧ Quotient.liftOn₂ u v
      (fun a b : Nonzero S ↦
        ∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧ c ∈ leftPrincipalIdeal b.1)
      (fun _ _ _ _ ha hb ↦ by
        rw [greenL_iff_leftPrincipalIdeal_eq.mp (greenLSetoidNonzero_r.mp ha),
          greenL_iff_leftPrincipalIdeal_eq.mp (greenLSetoidNonzero_r.mp hb)]) := by
  rfl

/-- Decidable adjacency on `smPiGL S` for finite semigroups with decidable equality. -/
instance instDecidableRelSMPiGLAdj {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] :
    DecidableRel (smPiGL S).Adj := fun u v ↦
  let _ : DecidablePred (IsZeroElem (S := S)) := fun x ↦ decidable_of_iff _ isZeroElem_iff.symm
  let _ : ∀ x y : S, Decidable (GreenLLE x y) := fun x y ↦
    decidable_of_iff _ greenLLE_iff_eq_or_exists_mul.symm
  let _ : DecidableRel (greenLSetoidNonzero S).r := fun a b ↦
    decidable_of_iff (GreenLLE a.1 b.1 ∧ GreenLLE b.1 a.1)
      (greenL_iff.symm.trans greenLSetoidNonzero_r.symm)
  let _ : DecidableEq (NonzeroGreenLClass S) := Quotient.decidableEq
  let _ : ∀ a b : Nonzero S,
      Decidable (∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal a.1 ∧
        c ∈ leftPrincipalIdeal b.1) := fun a b ↦
    decidable_of_iff (∃ c : S, ¬ IsZeroElem c ∧ GreenLLE c a.1 ∧ GreenLLE c b.1)
      (exists_congr fun _ ↦ by simp only [mem_leftPrincipalIdeal_iff])
  decidable_of_iff _ smPiGL_adj_iff_lift.symm

/-- Setoid on `Nonzero S` induced by Green's $\mathcal{R}$-relation. -/
def greenRSetoidNonzero (S : Type*) [Semigroup S] : Setoid (Nonzero S) where
  r a b := GreenR a.1 b.1
  iseqv := ⟨fun a ↦ GreenR.refl a.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =] theorem greenRSetoidNonzero_r {S : Type*} [Semigroup S] {a b : Nonzero S} :
    (greenRSetoidNonzero S).r a b ↔ GreenR a.1 b.1 := by rfl

/-- Quotient type of $\mathcal{R}$-classes of non-zero elements of $S$. -/
abbrev NonzeroGreenRClass (S : Type*) [Semigroup S] : Type _ :=
  Quotient (greenRSetoidNonzero S)

/-- The skeletal principal right ideal graph $\mathbf{smPiG}_{\mathcal{R}}(S)$ on the
$\mathcal{R}$-classes of non-zero elements of $S$. -/
def smPiGR (S : Type*) [Semigroup S] : SimpleGraph (NonzeroGreenRClass S) where
  Adj u v := u ≠ v ∧ Quotient.liftOn₂ u v
    (fun a b : Nonzero S ↦
      ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1)
    (fun _ _ _ _ ha hb ↦ by
      rw [greenR_iff_rightPrincipalIdeal_eq.mp ha, greenR_iff_rightPrincipalIdeal_eq.mp hb])
  symm := ⟨fun u v ↦ Quotient.inductionOn₂ u v fun _ _ h ↦ by
    rcases h with ⟨hne, c, hc, hca, hcb⟩
    exact ⟨hne.symm, c, hc, hcb, hca⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `smPiGR`. -/
lemma smPiGR_def (S : Type*) [Semigroup S] :
    smPiGR S =
      { Adj := fun u v ↦ u ≠ v ∧ Quotient.liftOn₂ u v
          (fun a b : Nonzero S ↦
            ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1)
          (fun _ _ _ _ ha hb ↦ by
            rw [greenR_iff_rightPrincipalIdeal_eq.mp ha, greenR_iff_rightPrincipalIdeal_eq.mp hb])
        symm := ⟨fun u v ↦ Quotient.inductionOn₂ u v fun _ _ h ↦ by
          rcases h with ⟨hne, c, hc, hca, hcb⟩
          exact ⟨hne.symm, c, hc, hcb, hca⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem smPiGR_adj_mk_iff {S : Type*} [Semigroup S] {a b : Nonzero S} :
    (smPiGR S).Adj (Quotient.mk (greenRSetoidNonzero S) a)
        (Quotient.mk (greenRSetoidNonzero S) b) ↔
      ¬ GreenR a.1 b.1 ∧
        ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1 := by
  exact and_congr (not_congr Quotient.eq) Iff.rfl

/-- Quotient-lifted characterization of adjacency in `smPiGR S`. -/
theorem smPiGR_adj_iff_lift {S : Type*} [Semigroup S] {u v : NonzeroGreenRClass S} :
    (smPiGR S).Adj u v ↔ u ≠ v ∧ Quotient.liftOn₂ u v
      (fun a b : Nonzero S ↦
        ∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧ c ∈ rightPrincipalIdeal b.1)
      (fun _ _ _ _ ha hb ↦ by
        rw [greenR_iff_rightPrincipalIdeal_eq.mp (greenRSetoidNonzero_r.mp ha),
          greenR_iff_rightPrincipalIdeal_eq.mp (greenRSetoidNonzero_r.mp hb)]) := by
  rfl

/-- Decidable adjacency on `smPiGR S` for finite semigroups with decidable equality. -/
instance instDecidableRelSMPiGRAdj {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] :
    DecidableRel (smPiGR S).Adj := fun u v ↦
  let _ : DecidablePred (IsZeroElem (S := S)) := fun x ↦ decidable_of_iff _ isZeroElem_iff.symm
  let _ : ∀ x y : S, Decidable (GreenRLE x y) := fun x y ↦
    decidable_of_iff _ greenRLE_iff_eq_or_exists_mul.symm
  let _ : DecidableRel (greenRSetoidNonzero S).r := fun a b ↦
    decidable_of_iff (GreenRLE a.1 b.1 ∧ GreenRLE b.1 a.1)
      (greenR_iff.symm.trans greenRSetoidNonzero_r.symm)
  let _ : DecidableEq (NonzeroGreenRClass S) := Quotient.decidableEq
  let _ : ∀ a b : Nonzero S,
      Decidable (∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal a.1 ∧
        c ∈ rightPrincipalIdeal b.1) := fun a b ↦
    decidable_of_iff (∃ c : S, ¬ IsZeroElem c ∧ GreenRLE c a.1 ∧ GreenRLE c b.1)
      (exists_congr fun _ ↦ by simp only [mem_rightPrincipalIdeal_iff])
  decidable_of_iff _ smPiGR_adj_iff_lift.symm

/-- For any semigroup $S$ with an involution $*$,
$\mathbf{smPiG}_{\mathcal{L}}(S) \simeq_g \mathbf{smPiG}_{\mathcal{R}}(S)$ via
$L_a \mapsto R_{a^*}$. -/
def smPiGLIsoSMPiGR (S : Type*) [Semigroup S] [StarMul S] : smPiGL S ≃g smPiGR S where
  toFun := Quotient.map (fun a ↦ ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩)
    fun _ _ h ↦ greenR_star_iff.mpr h
  invFun := Quotient.map (fun a ↦ ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩)
    fun _ _ (h : GreenR _ _) ↦ greenR_star_iff.mp (by simpa only [star_star] using h)
  left_inv u := Quotient.inductionOn u fun a ↦
    congrArg (Quotient.mk (greenLSetoidNonzero S)) (Subtype.ext (star_star a.1))
  right_inv v := Quotient.inductionOn v fun a ↦
    congrArg (Quotient.mk (greenRSetoidNonzero S)) (Subtype.ext (star_star a.1))
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun a b ↦ by
    change (smPiGR S).Adj
      (Quotient.mk (greenRSetoidNonzero S) ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩)
      (Quotient.mk (greenRSetoidNonzero S) ⟨star b.1, mt isZeroElem_star_iff.mp b.2⟩) ↔ _
    rw [smPiGR_adj_mk_iff, smPiGL_adj_mk_iff, greenR_star_iff]
    refine and_congr_right fun _ ↦
      star_involutive.surjective.exists.trans <| exists_congr fun c ↦ ?_
    simp only [isZeroElem_star_iff, mem_rightPrincipalIdeal_star_iff]

@[simp] theorem smPiGLIsoSMPiGR_apply {S : Type*} [Semigroup S] [StarMul S] (a : Nonzero S) :
    smPiGLIsoSMPiGR S (Quotient.mk (greenLSetoidNonzero S) a) =
      Quotient.mk (greenRSetoidNonzero S) ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩ := by rfl

@[simp] theorem smPiGLIsoSMPiGR_symm_apply {S : Type*} [Semigroup S] [StarMul S] (a : Nonzero S) :
    (smPiGLIsoSMPiGR S).symm (Quotient.mk (greenRSetoidNonzero S) a) =
      Quotient.mk (greenLSetoidNonzero S) ⟨star a.1, mt isZeroElem_star_iff.mp a.2⟩ := by rfl

/-- A multiplicative equivalence $e : S \simeq^* T$ induces a graph isomorphism
$\mathbf{smPiG}_{\mathcal{L}}(S) \simeq_g \mathbf{smPiG}_{\mathcal{L}}(T)$. -/
def smPiGLIsoOfMulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    smPiGL S ≃g smPiGL T where
  toFun := Quotient.map (fun a ↦ ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩)
    fun _ _ h ↦ e.greenL_iff.mpr h
  invFun := Quotient.map (fun b ↦ ⟨e.symm b.1, mt (mulEquiv_isZeroElem_iff e.symm).mp b.2⟩)
    fun _ _ h ↦ e.symm.greenL_iff.mpr h
  left_inv u := Quotient.inductionOn u fun a ↦
    congrArg (Quotient.mk (greenLSetoidNonzero S)) (Subtype.ext (e.symm_apply_apply a.1))
  right_inv v := Quotient.inductionOn v fun b ↦
    congrArg (Quotient.mk (greenLSetoidNonzero T)) (Subtype.ext (e.apply_symm_apply b.1))
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun a b ↦ by
    change (smPiGL T).Adj
      (Quotient.mk (greenLSetoidNonzero T) ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩)
      (Quotient.mk (greenLSetoidNonzero T) ⟨e b.1, mt (mulEquiv_isZeroElem_iff e).mp b.2⟩) ↔ _
    rw [smPiGL_adj_mk_iff, smPiGL_adj_mk_iff, e.greenL_iff]
    refine and_congr_right fun _ ↦ e.surjective.exists.trans <| exists_congr fun c ↦ ?_
    simp only [mulEquiv_isZeroElem_iff e, mem_leftPrincipalIdeal_iff, e.greenLLE_iff]

@[simp] theorem smPiGLIsoOfMulEquiv_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : Nonzero S) :
    smPiGLIsoOfMulEquiv e (Quotient.mk (greenLSetoidNonzero S) a) =
      Quotient.mk (greenLSetoidNonzero T) ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩ := by rfl

@[simp] theorem smPiGLIsoOfMulEquiv_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : Nonzero T) :
    (smPiGLIsoOfMulEquiv e).symm (Quotient.mk (greenLSetoidNonzero T) b) =
      Quotient.mk (greenLSetoidNonzero S)
        ⟨e.symm b.1, mt (mulEquiv_isZeroElem_iff e.symm).mp b.2⟩ := by rfl

/-- A multiplicative equivalence $e : S \simeq^* T$ induces a graph isomorphism
$\mathbf{smPiG}_{\mathcal{R}}(S) \simeq_g \mathbf{smPiG}_{\mathcal{R}}(T)$. -/
def smPiGRIsoOfMulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    smPiGR S ≃g smPiGR T where
  toFun := Quotient.map (fun a ↦ ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩)
    fun _ _ h ↦ e.greenR_iff.mpr h
  invFun := Quotient.map (fun b ↦ ⟨e.symm b.1, mt (mulEquiv_isZeroElem_iff e.symm).mp b.2⟩)
    fun _ _ h ↦ e.symm.greenR_iff.mpr h
  left_inv u := Quotient.inductionOn u fun a ↦
    congrArg (Quotient.mk (greenRSetoidNonzero S)) (Subtype.ext (e.symm_apply_apply a.1))
  right_inv v := Quotient.inductionOn v fun b ↦
    congrArg (Quotient.mk (greenRSetoidNonzero T)) (Subtype.ext (e.apply_symm_apply b.1))
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun a b ↦ by
    change (smPiGR T).Adj
      (Quotient.mk (greenRSetoidNonzero T) ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩)
      (Quotient.mk (greenRSetoidNonzero T) ⟨e b.1, mt (mulEquiv_isZeroElem_iff e).mp b.2⟩) ↔ _
    rw [smPiGR_adj_mk_iff, smPiGR_adj_mk_iff, e.greenR_iff]
    refine and_congr_right fun _ ↦ e.surjective.exists.trans <| exists_congr fun c ↦ ?_
    simp only [mulEquiv_isZeroElem_iff e, mem_rightPrincipalIdeal_iff, e.greenRLE_iff]

@[simp] theorem smPiGRIsoOfMulEquiv_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : Nonzero S) :
    smPiGRIsoOfMulEquiv e (Quotient.mk (greenRSetoidNonzero S) a) =
      Quotient.mk (greenRSetoidNonzero T) ⟨e a.1, mt (mulEquiv_isZeroElem_iff e).mp a.2⟩ := by rfl

@[simp] theorem smPiGRIsoOfMulEquiv_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : Nonzero T) :
    (smPiGRIsoOfMulEquiv e).symm (Quotient.mk (greenRSetoidNonzero T) b) =
      Quotient.mk (greenRSetoidNonzero S)
        ⟨e.symm b.1, mt (mulEquiv_isZeroElem_iff e.symm).mp b.2⟩ := by rfl

end SkeletalQuotientGraphs

end Papers.arxiv_2509_15656
