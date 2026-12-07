module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import Papers.arxiv_2509_15656.PrincipalIdealGraph

/-!
# Principal Ideal Graphs and Skeletals of Inverse Semigroups

Formalizes the general inverse-semigroup results of Section 5 (`\label{sect:inversesemigroup}`,
lines 239–270) of `main.tex` (C S Preenu, R S Indu, and Sijo
George, "On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656).

## Main declarations

- `Papers.arxiv_2509_15656.IsAbsorbingZero`, `Papers.arxiv_2509_15656.IsTwoSidedOne`,
  `Papers.arxiv_2509_15656.leftPrincipalIdeal_eq_mul_of_isIdempotentElem`,
  `Papers.arxiv_2509_15656.leftPrincipalIdeal_inter_eq_of_isIdempotentElem`,
  `Papers.arxiv_2509_15656.rightPrincipalIdeal_inter_eq_of_isIdempotentElem`,
  `Papers.arxiv_2509_15656.isZeroElem_mul_star_self_mul_star_self_iff`: zero/one mixins, ideal
  intersections, and zero-element equivalences in inverse semigroups.
- `Papers.arxiv_2509_15656.mPiGL_adj_of_isIdempotentElem`,
  `Papers.arxiv_2509_15656.mPiGL_adj_of_isIdempotentElem_ne_zero`,
  `Papers.arxiv_2509_15656.mPiGR_adj_of_isIdempotentElem`,
  `Papers.arxiv_2509_15656.mPiGR_adj_of_isIdempotentElem_ne_zero`: adjacency of non-zero
  idempotents.
- `Papers.arxiv_2509_15656.mPiGL_adj_iff_inverse`,
  `Papers.arxiv_2509_15656.mPiGL_adj_iff_ne_zero_inverse`,
  `Papers.arxiv_2509_15656.mPiGR_adj_iff_inverse`,
  `Papers.arxiv_2509_15656.mPiGR_adj_iff_ne_zero_inverse`: general adjacency characterizations
  in $\mathbf{mPiG}_{\mathcal{L}}(S)$ and $\mathbf{mPiG}_{\mathcal{R}}(S)$.
- `Papers.arxiv_2509_15656.NonzeroIdempotent`,
  `Papers.arxiv_2509_15656.nonzeroIdempotentGraph`,
  `Papers.arxiv_2509_15656.nonzeroGreenLClassEquivNonzeroIdempotent`,
  `Papers.arxiv_2509_15656.smPiGLIsoNonzeroIdempotent`,
  `Papers.arxiv_2509_15656.existsUnique_nonzeroIdempotent_greenLClass`,
  `Papers.arxiv_2509_15656.smPiGL_adj_idempotent_iff`,
  `Papers.arxiv_2509_15656.smPiGL_adj_idempotent_ne_zero_iff`,
  `Papers.arxiv_2509_15656.nonzeroGreenRClassEquivNonzeroIdempotent`,
  `Papers.arxiv_2509_15656.smPiGRIsoNonzeroIdempotent`: skeletal graph isomorphisms onto the
  non-zero idempotent graph.
- `Papers.arxiv_2509_15656.mPiGL_eq_top_of_noZero`,
  `Papers.arxiv_2509_15656.mPiGR_eq_top_of_noZero`,
  `Papers.arxiv_2509_15656.smPiGL_eq_top_of_noZero`,
  `Papers.arxiv_2509_15656.smPiGR_eq_top_of_noZero`: completeness without an absorbing zero.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`),
  Section `\label{sect:inversesemigroup}` (lines 239–270):
  - Ideal intersection (L241): `leftPrincipalIdeal_eq_mul_of_isIdempotentElem`,
    `leftPrincipalIdeal_inter_eq_of_isIdempotentElem`,
    `rightPrincipalIdeal_inter_eq_of_isIdempotentElem`
  - Lemma 5.1 (L242–247): `mPiGL_adj_of_isIdempotentElem`,
    `mPiGL_adj_of_isIdempotentElem_ne_zero`,
    `mPiGR_adj_of_isIdempotentElem`, `mPiGR_adj_of_isIdempotentElem_ne_zero`
  - Theorem 5.2 (L250–259): `isZeroElem_mul_star_self_mul_star_self_iff`,
    `mPiGL_adj_iff_inverse`, `mPiGL_adj_iff_ne_zero_inverse`,
    `mPiGR_adj_iff_inverse`, `mPiGR_adj_iff_ne_zero_inverse`
  - Theorem 5.3 (L261–267): `NonzeroIdempotent`, `nonzeroIdempotentGraph`,
    `nonzeroGreenLClassEquivNonzeroIdempotent`, `smPiGLIsoNonzeroIdempotent`,
    `existsUnique_nonzeroIdempotent_greenLClass`, `smPiGL_adj_idempotent_iff`,
    `smPiGL_adj_idempotent_ne_zero_iff`,
    `nonzeroGreenRClassEquivNonzeroIdempotent`, `smPiGRIsoNonzeroIdempotent`,
    `existsUnique_nonzeroIdempotent_greenRClass`, `smPiGR_adj_idempotent_iff`,
    `smPiGR_adj_idempotent_ne_zero_iff`
  - No-zero completeness (L269): `mPiGL_eq_top_of_noZero`, `mPiGR_eq_top_of_noZero`,
    `smPiGL_eq_top_of_noZero`, `smPiGR_eq_top_of_noZero`
-/

public section

namespace Papers.arxiv_2509_15656

open Semigroup InverseSemigroup

/-! ### 1. Zero/One Mixins and Inverse-Semigroup Ideal/Zero Lemmas -/

section ZeroOneMixins

/-- Property mixin recording that `0 : S` is a two-sided absorbing zero in a semigroup `S`. -/
class IsAbsorbingZero (S : Type*) [Semigroup S] [Zero S] : Prop where
  /-- The distinguished element `0 : S` satisfies `Semigroup.IsZeroElem`. -/
  isZeroElem_zero : IsZeroElem (0 : S)

/-- Every `SemigroupWithZero` satisfies `IsAbsorbingZero`. -/
instance instIsAbsorbingZeroOfSemigroupWithZero {S : Type*} [SemigroupWithZero S] :
    IsAbsorbingZero S where
  isZeroElem_zero x := ⟨zero_mul x, mul_zero x⟩

/-- In a semigroup with an absorbing zero, `IsZeroElem x` is equivalent to `x = 0`. -/
theorem isZeroElem_iff_eq_zero_of_isAbsorbingZero {S : Type*} [Semigroup S] [Zero S]
    [IsAbsorbingZero S] {x : S} : IsZeroElem x ↔ x = 0 :=
  ⟨fun hx ↦ hx.unique IsAbsorbingZero.isZeroElem_zero,
   fun h ↦ h ▸ IsAbsorbingZero.isZeroElem_zero⟩

/-- Property mixin recording that `1 : S` is a two-sided identity in a semigroup `S`. -/
class IsTwoSidedOne (S : Type*) [Semigroup S] [One S] : Prop where
  /-- Left identity law `1 * x = x`. -/
  one_mul (x : S) : 1 * x = x
  /-- Right identity law `x * 1 = x`. -/
  mul_one (x : S) : x * 1 = x

/-- Every `Monoid` satisfies `IsTwoSidedOne`. -/
instance instIsTwoSidedOneOfMonoid {M : Type*} [Monoid M] : IsTwoSidedOne M where
  one_mul := _root_.one_mul
  mul_one := _root_.mul_one

end ZeroOneMixins

section InverseAlgebraicHelpers

/-- In a semigroup, any element $\le_{\mathcal{L}}$ an absorbing zero $z$ equals $z$. -/
theorem eq_of_isZeroElem_of_greenLLE {S : Type*} [Semigroup S] {a z : S}
    (hz : IsZeroElem z) (h : GreenLLE a z) : a = z := by
  rcases greenLLE_iff_eq_or_exists_mul.mp h with rfl | ⟨u, rfl⟩
  · rfl
  · exact (hz u).2

/-- In a semigroup, any element $\le_{\mathcal{R}}$ an absorbing zero $z$ equals $z$. -/
theorem eq_of_isZeroElem_of_greenRLE {S : Type*} [Semigroup S] {a z : S}
    (hz : IsZeroElem z) (h : GreenRLE a z) : a = z := by
  rcases greenRLE_iff_eq_or_exists_mul.mp h with rfl | ⟨u, rfl⟩
  · rfl
  · exact (hz u).1

/-- A principal left ideal $S^1 z$ contains a non-zero element iff $z$ is not a zero element. -/
theorem exists_not_isZeroElem_mem_leftPrincipalIdeal_iff {S : Type*} [Semigroup S] {z : S} :
    (∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal z) ↔ ¬ IsZeroElem z :=
  ⟨fun ⟨_, hc, hcz⟩ hz ↦ hc (eq_of_isZeroElem_of_greenLLE hz hcz ▸ hz),
   fun hz ↦ ⟨z, hz, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl z)⟩⟩

/-- A principal right ideal $z S^1$ contains a non-zero element iff $z$ is not a zero element. -/
theorem exists_not_isZeroElem_mem_rightPrincipalIdeal_iff {S : Type*} [Semigroup S] {z : S} :
    (∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal z) ↔ ¬ IsZeroElem z :=
  ⟨fun ⟨_, hc, hcz⟩ hz ↦ hc (eq_of_isZeroElem_of_greenRLE hz hcz ▸ hz),
   fun hz ↦ ⟨z, hz, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl z)⟩⟩

/-- For any idempotent $e$ in a semigroup $S$, $S^1 e = S e$. -/
theorem leftPrincipalIdeal_eq_mul_of_isIdempotentElem {S : Type*} [Semigroup S] {e : S}
    (he : IsIdempotentElem e) : leftPrincipalIdeal e = {x : S | ∃ s : S, s * e = x} := by
  ext x
  simp only [mem_leftPrincipalIdeal_iff, greenLLE_iff_eq_or_exists_mul, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨e, hx ▸ he.eq⟩) id, fun h ↦ Or.inr h⟩

/-- For any idempotent $e$ in a semigroup $S$, $e S^1 = e S$. -/
theorem rightPrincipalIdeal_eq_mul_of_isIdempotentElem {S : Type*} [Semigroup S] {e : S}
    (he : IsIdempotentElem e) : rightPrincipalIdeal e = {x : S | ∃ s : S, e * s = x} := by
  ext x
  simp only [mem_rightPrincipalIdeal_iff, greenRLE_iff_eq_or_exists_mul, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨e, hx ▸ he.eq⟩) id, fun h ↦ Or.inr h⟩

/-- In an inverse semigroup $S$, every element $x$ generates the same left ideal as $x^* x$. -/
theorem leftPrincipalIdeal_eq_star_mul_self {S : Type*} [InverseSemigroup S] (x : S) :
    leftPrincipalIdeal x = leftPrincipalIdeal (star x * x) :=
  greenL_iff_leftPrincipalIdeal_eq.mp (InverseSemigroup.greenL_star_mul_self x)

/-- In an inverse semigroup $S$, every element $x$ generates the same right ideal as $x x^*$. -/
theorem rightPrincipalIdeal_eq_mul_star_self {S : Type*} [InverseSemigroup S] (x : S) :
    rightPrincipalIdeal x = rightPrincipalIdeal (x * star x) :=
  greenR_iff_rightPrincipalIdeal_eq.mp (InverseSemigroup.greenR_mul_star_self x)

/-- In an inverse semigroup $S$, $x^* x$ is an absorbing zero iff $x$ is an absorbing zero. -/
theorem isZeroElem_star_mul_self_iff {S : Type*} [InverseSemigroup S] {x : S} :
    IsZeroElem (star x * x) ↔ IsZeroElem x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : x = x * (star x * x) :=
      (InverseSemigroup.mul_star_mul_self x).symm.trans (mul_assoc x (star x) x)
    rwa [hx, (h x).2]
  · rwa [(h (star x)).2]

/-- In an inverse semigroup $S$, $x x^*$ is an absorbing zero iff $x$ is an absorbing zero. -/
theorem isZeroElem_mul_star_self_iff {S : Type*} [InverseSemigroup S] {x : S} :
    IsZeroElem (x * star x) ↔ IsZeroElem x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : x = (x * star x) * x := (InverseSemigroup.mul_star_mul_self x).symm
    rwa [hx, (h x).1]
  · rwa [(h (star x)).1]

/-- For idempotents $e, f$ in an inverse semigroup $S$, $S^1 e \cap S^1 f = S^1 (e f)$. -/
theorem leftPrincipalIdeal_inter_eq_of_isIdempotentElem {S : Type*} [InverseSemigroup S] {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    leftPrincipalIdeal e ∩ leftPrincipalIdeal f = leftPrincipalIdeal (e * f) := by
  ext x; simp only [Set.mem_inter_iff, mem_leftPrincipalIdeal_iff]
  refine ⟨fun ⟨hxe, hxf⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmul : x * (e * f) = x := by
      rw [← mul_assoc, he.mul_eq_left_of_greenLLE hxe, hf.mul_eq_left_of_greenLLE hxf]
    exact hmul ▸ greenLLE_mul_left x (e * f)
  · refine ⟨h.trans ?_, h.trans (greenLLE_mul_left e f)⟩
    rw [InverseSemigroup.comm_of_idempotent he.eq hf.eq]; exact greenLLE_mul_left f e

/-- For idempotents $e, f$ in an inverse semigroup $S$, $e S^1 \cap f S^1 = (e f) S^1$. -/
theorem rightPrincipalIdeal_inter_eq_of_isIdempotentElem {S : Type*} [InverseSemigroup S]
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    rightPrincipalIdeal e ∩ rightPrincipalIdeal f = rightPrincipalIdeal (e * f) := by
  ext x; simp only [Set.mem_inter_iff, mem_rightPrincipalIdeal_iff]
  refine ⟨fun ⟨hxe, hxf⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmul : (e * f) * x = x := by
      rw [mul_assoc, hf.mul_eq_right_of_greenRLE hxf, he.mul_eq_right_of_greenRLE hxe]
    exact hmul ▸ greenRLE_mul_right (e * f) x
  · refine ⟨h.trans (greenRLE_mul_right e f), h.trans ?_⟩
    rw [InverseSemigroup.comm_of_idempotent he.eq hf.eq]; exact greenRLE_mul_right f e

/-- In any inverse semigroup $S$, $(x^* x)(y^* y)$ is an absorbing zero iff $x y^*$ is an
absorbing zero. -/
theorem isZeroElem_mul_star_self_mul_star_self_iff {S : Type*} [InverseSemigroup S] {x y : S} :
    IsZeroElem ((star x * x) * (star y * y)) ↔ IsZeroElem (x * star y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : x * star y = x * ((star x * x) * (star y * y)) * star y := by
      calc x * star y = (x * star x * x) * (star y * y * star y) := by
            rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.star_mul_self_mul_star]
        _ = x * ((star x * x) * (star y * y)) * star y := by simp only [mul_assoc]
    rw [heq, (h x).2, (h (star y)).1]; exact h
  · have heq : (star x * x) * (star y * y) = star x * (x * star y) * y := by simp only [mul_assoc]
    rw [heq, (h (star x)).2, (h y).1]; exact h

/-- Dual zero-element equivalence: in any inverse semigroup $S$, $(x x^*)(y y^*)$ is an
absorbing zero iff $x^* y$ is an absorbing zero. -/
theorem isZeroElem_mul_star_mul_mul_star_iff {S : Type*} [InverseSemigroup S] {x y : S} :
    IsZeroElem ((x * star x) * (y * star y)) ↔ IsZeroElem (star x * y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : star x * y = star x * ((x * star x) * (y * star y)) * y := by
      calc star x * y = (star x * x * star x) * (y * star y * y) := by
            rw [InverseSemigroup.star_mul_self_mul_star, InverseSemigroup.mul_star_mul_self]
        _ = star x * ((x * star x) * (y * star y)) * y := by simp only [mul_assoc]
    rw [heq, (h (star x)).2, (h y).1]; exact h
  · have heq : (x * star x) * (y * star y) = x * (star x * y) * star y := by simp only [mul_assoc]
    rw [heq, (h x).2, (h (star y)).1]; exact h

end InverseAlgebraicHelpers

/-! ### 2. Adjacency Characterizations in $\mathbf{mPiG}_{\mathcal{L}}$ and
$\mathbf{mPiG}_{\mathcal{R}}$ -/

section AdjacencyCharacterizations

/-- Two non-zero idempotents $e, f$ in an inverse semigroup $S$ are adjacent in
$\mathbf{mPiG}_{\mathcal{L}}(S)$ iff $e \ne f$ and $e f$ is not an absorbing zero. -/
theorem mPiGL_adj_of_isIdempotentElem {S : Type*} [InverseSemigroup S] {e f : Nonzero S}
    (he : IsIdempotentElem e.1) (hf : IsIdempotentElem f.1) :
    (mPiGL S).Adj e f ↔ e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1) := by
  rw [mPiGL_adj]; refine and_congr_right fun _ ↦ ?_
  calc (∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal e.1 ∧ c ∈ leftPrincipalIdeal f.1) ↔
        (∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal e.1 ∩ leftPrincipalIdeal f.1) := by
          simp only [Set.mem_inter_iff]
    _ ↔ ¬ IsZeroElem (e.1 * f.1) := by
          rw [leftPrincipalIdeal_inter_eq_of_isIdempotentElem he hf,
            exists_not_isZeroElem_mem_leftPrincipalIdeal_iff]

/-- Zero-element specialization: non-zero idempotents $e, f$ in an inverse semigroup with absorbing
zero $0$ are adjacent in $\mathbf{mPiG}_{\mathcal{L}}(S)$ iff $e \ne f$ and $e f \ne 0$. -/
theorem mPiGL_adj_of_isIdempotentElem_ne_zero {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : Nonzero S} (he : IsIdempotentElem e.1)
    (hf : IsIdempotentElem f.1) :
    (mPiGL S).Adj e f ↔ e ≠ f ∧ e.1 * f.1 ≠ 0 := by
  rw [mPiGL_adj_of_isIdempotentElem he hf, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

/-- Two non-zero idempotents $e, f$ in an inverse semigroup $S$ are adjacent in
$\mathbf{mPiG}_{\mathcal{R}}(S)$ iff $e \ne f$ and $e f$ is not an absorbing zero. -/
theorem mPiGR_adj_of_isIdempotentElem {S : Type*} [InverseSemigroup S] {e f : Nonzero S}
    (he : IsIdempotentElem e.1) (hf : IsIdempotentElem f.1) :
    (mPiGR S).Adj e f ↔ e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1) := by
  rw [mPiGR_adj]; refine and_congr_right fun _ ↦ ?_
  calc (∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal e.1 ∧ c ∈ rightPrincipalIdeal f.1) ↔
        (∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal e.1 ∩ rightPrincipalIdeal f.1) := by
          simp only [Set.mem_inter_iff]
    _ ↔ ¬ IsZeroElem (e.1 * f.1) := by
          rw [rightPrincipalIdeal_inter_eq_of_isIdempotentElem he hf,
            exists_not_isZeroElem_mem_rightPrincipalIdeal_iff]

/-- Zero-element specialization: non-zero idempotents $e, f$ in an inverse semigroup with absorbing
zero $0$ are adjacent in $\mathbf{mPiG}_{\mathcal{R}}(S)$ iff $e \ne f$ and $e f \ne 0$. -/
theorem mPiGR_adj_of_isIdempotentElem_ne_zero {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : Nonzero S} (he : IsIdempotentElem e.1)
    (hf : IsIdempotentElem f.1) :
    (mPiGR S).Adj e f ↔ e ≠ f ∧ e.1 * f.1 ≠ 0 := by
  rw [mPiGR_adj_of_isIdempotentElem he hf, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

/-- Characterization of non-zero intersection of principal left ideals in an inverse semigroup. -/
theorem exists_leftPrincipalIdeal_inter_iff_inverse {S : Type*} [InverseSemigroup S] (x y : S) :
    (∃ c : S, ¬ IsZeroElem c ∧ c ∈ leftPrincipalIdeal x ∧ c ∈ leftPrincipalIdeal y) ↔
      ¬ IsZeroElem (x * star y) := by
  rw [leftPrincipalIdeal_eq_star_mul_self x, leftPrincipalIdeal_eq_star_mul_self y]
  have hinter : leftPrincipalIdeal (star x * x) ∩ leftPrincipalIdeal (star y * y) =
      leftPrincipalIdeal ((star x * x) * (star y * y)) :=
    leftPrincipalIdeal_inter_eq_of_isIdempotentElem
      (star_mul_self_mem_idempotents x) (star_mul_self_mem_idempotents y)
  simp only [← Set.mem_inter_iff, hinter, exists_not_isZeroElem_mem_leftPrincipalIdeal_iff]
  exact isZeroElem_mul_star_self_mul_star_self_iff.not

/-- Characterization of non-zero intersection of principal right ideals in an inverse semigroup. -/
theorem exists_rightPrincipalIdeal_inter_iff_inverse {S : Type*} [InverseSemigroup S] (x y : S) :
    (∃ c : S, ¬ IsZeroElem c ∧ c ∈ rightPrincipalIdeal x ∧ c ∈ rightPrincipalIdeal y) ↔
      ¬ IsZeroElem (star x * y) := by
  rw [rightPrincipalIdeal_eq_mul_star_self x, rightPrincipalIdeal_eq_mul_star_self y]
  have hinter : rightPrincipalIdeal (x * star x) ∩ rightPrincipalIdeal (y * star y) =
      rightPrincipalIdeal ((x * star x) * (y * star y)) :=
    rightPrincipalIdeal_inter_eq_of_isIdempotentElem
      (mul_star_self_mem_idempotents x) (mul_star_self_mem_idempotents y)
  simp only [← Set.mem_inter_iff, hinter, exists_not_isZeroElem_mem_rightPrincipalIdeal_iff]
  exact isZeroElem_mul_star_mul_mul_star_iff.not

/-- In an inverse semigroup $S$, non-zero elements $x, y$ are adjacent in
$\mathbf{mPiG}_{\mathcal{L}}(S)$ iff $x \ne y$ and $x y^*$ is not an absorbing zero. -/
theorem mPiGL_adj_iff_inverse {S : Type*} [InverseSemigroup S] {x y : Nonzero S} :
    (mPiGL S).Adj x y ↔ x ≠ y ∧ ¬ IsZeroElem (x.1 * star y.1) :=
  mPiGL_adj.trans (and_congr_right fun _ ↦ exists_leftPrincipalIdeal_inter_iff_inverse x.1 y.1)

/-- Zero-element specialization: in an inverse semigroup with absorbing zero $0$, non-zero
elements $x, y$ are adjacent in $\mathbf{mPiG}_{\mathcal{L}}(S)$ iff $x \ne y$ and
$x y^* \ne 0$. -/
theorem mPiGL_adj_iff_ne_zero_inverse {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {x y : Nonzero S} :
    (mPiGL S).Adj x y ↔ x ≠ y ∧ x.1 * star y.1 ≠ 0 := by
  rw [mPiGL_adj_iff_inverse, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

/-- In an inverse semigroup $S$, non-zero elements $x, y$ are adjacent in
$\mathbf{mPiG}_{\mathcal{R}}(S)$ iff $x \ne y$ and $x^* y$ is not an absorbing zero. -/
theorem mPiGR_adj_iff_inverse {S : Type*} [InverseSemigroup S] {x y : Nonzero S} :
    (mPiGR S).Adj x y ↔ x ≠ y ∧ ¬ IsZeroElem (star x.1 * y.1) :=
  mPiGR_adj.trans (and_congr_right fun _ ↦ exists_rightPrincipalIdeal_inter_iff_inverse x.1 y.1)

/-- Zero-element specialization: in an inverse semigroup with absorbing zero $0$, non-zero
elements $x, y$ are adjacent in $\mathbf{mPiG}_{\mathcal{R}}(S)$ iff $x \ne y$ and
$x^* y \ne 0$. -/
theorem mPiGR_adj_iff_ne_zero_inverse {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {x y : Nonzero S} :
    (mPiGR S).Adj x y ↔ x ≠ y ∧ star x.1 * y.1 ≠ 0 := by
  rw [mPiGR_adj_iff_inverse, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

end AdjacencyCharacterizations

/-! ### 3. Nonzero Idempotent Graph and Skeletal Isomorphisms -/

section NonzeroIdempotentsAndSkeletal

/-- The subtype of non-zero idempotents $\{e \in S \mid \neg \mathrm{IsZeroElem}(e) \land
e^2 = e\}$ of a semigroup $S$. -/
abbrev NonzeroIdempotent (S : Type*) [Semigroup S] : Type _ :=
  {e : S // ¬ IsZeroElem e ∧ IsIdempotentElem e}

/-- Definitional expansion of `NonzeroIdempotent`. -/
lemma nonzeroIdempotent_def (S : Type*) [Semigroup S] :
    NonzeroIdempotent S = {e : S // ¬ IsZeroElem e ∧ IsIdempotentElem e} := rfl

/-- Extensionality for `NonzeroIdempotent`. -/
theorem nonzeroIdempotent_ext {S : Type*} [Semigroup S] {a b : NonzeroIdempotent S}
    (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- The simple graph on non-zero idempotents of an inverse semigroup $S$, where distinct
idempotents $e \ne f$ are adjacent iff their product $e f$ is not an absorbing zero. -/
def nonzeroIdempotentGraph (S : Type*) [InverseSemigroup S] :
    SimpleGraph (NonzeroIdempotent S) where
  Adj e f := e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1)
  symm := ⟨fun e f ⟨hne, hnz⟩ ↦
    ⟨hne.symm, by rwa [InverseSemigroup.comm_of_idempotent f.2.2.eq e.2.2.eq]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `nonzeroIdempotentGraph`. -/
lemma nonzeroIdempotentGraph_def (S : Type*) [InverseSemigroup S] :
    nonzeroIdempotentGraph S =
      { Adj := fun e f ↦ e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1)
        symm := ⟨fun e f ⟨hne, hnz⟩ ↦
          ⟨hne.symm, by rwa [InverseSemigroup.comm_of_idempotent f.2.2.eq e.2.2.eq]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem nonzeroIdempotentGraph_adj {S : Type*} [InverseSemigroup S]
    {e f : NonzeroIdempotent S} :
    (nonzeroIdempotentGraph S).Adj e f ↔ e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1) := by rfl

/-- Zero-element characterization of adjacency in `nonzeroIdempotentGraph S`. -/
theorem nonzeroIdempotentGraph_adj_iff_ne_zero {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : NonzeroIdempotent S} :
    (nonzeroIdempotentGraph S).Adj e f ↔ e ≠ f ∧ e.1 * f.1 ≠ 0 := by
  rw [nonzeroIdempotentGraph_adj, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

/-- Canonical bijection between non-zero $\mathcal{L}$-classes and non-zero idempotents in an
inverse semigroup $S$, mapping $L_x \mapsto x^* x$ and $e \mapsto L_e$. -/
def nonzeroGreenLClassEquivNonzeroIdempotent (S : Type*) [InverseSemigroup S] :
    NonzeroGreenLClass S ≃ NonzeroIdempotent S where
  toFun := Quotient.lift
    (fun x : Nonzero S ↦
      ⟨star x.1 * x.1, mt isZeroElem_star_mul_self_iff.mp x.2,
        star_mul_self_mem_idempotents x.1⟩)
    fun _ _ h ↦ nonzeroIdempotent_ext
      (InverseSemigroup.greenL_iff_star_mul_eq.mp (greenLSetoidNonzero_r.mp h))
  invFun e := Quotient.mk (greenLSetoidNonzero S) ⟨e.1, e.2.1⟩
  left_inv u := Quotient.inductionOn u fun x ↦
    Quotient.sound (greenLSetoidNonzero_r.mpr (InverseSemigroup.greenL_star_mul_self x.1).symm)
  right_inv e := nonzeroIdempotent_ext <| by
    change star e.1 * e.1 = e.1
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents e.2.2, e.2.2.eq]

@[simp] theorem nonzeroGreenLClassEquivNonzeroIdempotent_apply_mk {S : Type*}
    [InverseSemigroup S] (x : Nonzero S) :
    nonzeroGreenLClassEquivNonzeroIdempotent S (Quotient.mk (greenLSetoidNonzero S) x) =
      ⟨star x.1 * x.1, mt isZeroElem_star_mul_self_iff.mp x.2,
        star_mul_self_mem_idempotents x.1⟩ := by rfl

@[simp] theorem nonzeroGreenLClassEquivNonzeroIdempotent_symm_apply {S : Type*}
    [InverseSemigroup S] (e : NonzeroIdempotent S) :
    (nonzeroGreenLClassEquivNonzeroIdempotent S).symm e =
      Quotient.mk (greenLSetoidNonzero S) ⟨e.1, e.2.1⟩ := by rfl

/-- Graph isomorphism $\mathbf{smPiG}_{\mathcal{L}}(S) \simeq_g \mathrm{nonzeroIdempotentGraph}(S)$
for any inverse semigroup $S$. -/
def smPiGLIsoNonzeroIdempotent (S : Type*) [InverseSemigroup S] :
    smPiGL S ≃g nonzeroIdempotentGraph S where
  toEquiv := nonzeroGreenLClassEquivNonzeroIdempotent S
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun a b ↦ by
    rw [nonzeroIdempotentGraph_adj, smPiGL_adj_mk_iff,
      (nonzeroGreenLClassEquivNonzeroIdempotent S).injective.ne_iff, ne_eq,
      not_congr Quotient.eq, greenLSetoidNonzero_r]
    refine and_congr_right fun _ ↦ ?_
    rw [exists_leftPrincipalIdeal_inter_iff_inverse]
    exact isZeroElem_mul_star_self_mul_star_self_iff.not

@[simp] theorem smPiGLIsoNonzeroIdempotent_apply {S : Type*} [InverseSemigroup S]
    (u : NonzeroGreenLClass S) :
    smPiGLIsoNonzeroIdempotent S u = nonzeroGreenLClassEquivNonzeroIdempotent S u := by rfl

@[simp] theorem smPiGLIsoNonzeroIdempotent_symm_apply {S : Type*} [InverseSemigroup S]
    (e : NonzeroIdempotent S) :
    (smPiGLIsoNonzeroIdempotent S).symm e =
      Quotient.mk (greenLSetoidNonzero S) ⟨e.1, e.2.1⟩ := by rfl

/-- Every non-zero $\mathcal{L}$-class of an inverse semigroup $S$ is represented by a unique
non-zero idempotent $e \in E(S)$. -/
theorem existsUnique_nonzeroIdempotent_greenLClass {S : Type*} [InverseSemigroup S]
    (u : NonzeroGreenLClass S) :
    ∃! e : NonzeroIdempotent S, u = Quotient.mk (greenLSetoidNonzero S) ⟨e.1, e.2.1⟩ :=
  ⟨nonzeroGreenLClassEquivNonzeroIdempotent S u,
    ((nonzeroGreenLClassEquivNonzeroIdempotent S).left_inv u).symm,
    fun e he ↦ by rw [he]; exact ((nonzeroGreenLClassEquivNonzeroIdempotent S).right_inv e).symm⟩

/-- In $\mathbf{smPiG}_{\mathcal{L}}(S)$, the $\mathcal{L}$-classes of non-zero idempotents
$e, f$ are adjacent iff $e \ne f$ and $e f$ is not an absorbing zero. -/
theorem smPiGL_adj_idempotent_iff {S : Type*} [InverseSemigroup S]
    {e f : NonzeroIdempotent S} :
    (smPiGL S).Adj (Quotient.mk (greenLSetoidNonzero S) ⟨e.1, e.2.1⟩)
        (Quotient.mk (greenLSetoidNonzero S) ⟨f.1, f.2.1⟩) ↔
      e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1) := by
  rw [← (smPiGLIsoNonzeroIdempotent S).map_adj_iff]
  simp only [← smPiGLIsoNonzeroIdempotent_symm_apply, RelIso.apply_symm_apply,
    nonzeroIdempotentGraph_adj]

/-- Zero-element specialization: in $\mathbf{smPiG}_{\mathcal{L}}(S)$ with absorbing zero $0$,
the $\mathcal{L}$-classes of non-zero idempotents $e, f$ are adjacent iff $e \ne f$ and
$e f \ne 0$. -/
theorem smPiGL_adj_idempotent_ne_zero_iff {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : NonzeroIdempotent S} :
    (smPiGL S).Adj (Quotient.mk (greenLSetoidNonzero S) ⟨e.1, e.2.1⟩)
        (Quotient.mk (greenLSetoidNonzero S) ⟨f.1, f.2.1⟩) ↔
      e ≠ f ∧ e.1 * f.1 ≠ 0 := by
  rw [smPiGL_adj_idempotent_iff, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

/-- Canonical bijection between non-zero $\mathcal{R}$-classes and non-zero idempotents in an
inverse semigroup $S$, mapping $R_x \mapsto x x^*$ and $e \mapsto R_e$. -/
def nonzeroGreenRClassEquivNonzeroIdempotent (S : Type*) [InverseSemigroup S] :
    NonzeroGreenRClass S ≃ NonzeroIdempotent S where
  toFun := Quotient.lift
    (fun x : Nonzero S ↦
      ⟨x.1 * star x.1, mt isZeroElem_mul_star_self_iff.mp x.2,
        mul_star_self_mem_idempotents x.1⟩)
    fun _ _ h ↦ nonzeroIdempotent_ext
      (InverseSemigroup.greenR_iff_mul_star_eq.mp (greenRSetoidNonzero_r.mp h))
  invFun e := Quotient.mk (greenRSetoidNonzero S) ⟨e.1, e.2.1⟩
  left_inv u := Quotient.inductionOn u fun x ↦
    Quotient.sound (greenRSetoidNonzero_r.mpr (InverseSemigroup.greenR_mul_star_self x.1).symm)
  right_inv e := nonzeroIdempotent_ext <| by
    change e.1 * star e.1 = e.1
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents e.2.2, e.2.2.eq]

@[simp] theorem nonzeroGreenRClassEquivNonzeroIdempotent_apply_mk {S : Type*}
    [InverseSemigroup S] (x : Nonzero S) :
    nonzeroGreenRClassEquivNonzeroIdempotent S (Quotient.mk (greenRSetoidNonzero S) x) =
      ⟨x.1 * star x.1, mt isZeroElem_mul_star_self_iff.mp x.2,
        mul_star_self_mem_idempotents x.1⟩ := by rfl

@[simp] theorem nonzeroGreenRClassEquivNonzeroIdempotent_symm_apply {S : Type*}
    [InverseSemigroup S] (e : NonzeroIdempotent S) :
    (nonzeroGreenRClassEquivNonzeroIdempotent S).symm e =
      Quotient.mk (greenRSetoidNonzero S) ⟨e.1, e.2.1⟩ := by rfl

/-- Graph isomorphism $\mathbf{smPiG}_{\mathcal{R}}(S) \simeq_g \mathrm{nonzeroIdempotentGraph}(S)$
for any inverse semigroup $S$. -/
def smPiGRIsoNonzeroIdempotent (S : Type*) [InverseSemigroup S] :
    smPiGR S ≃g nonzeroIdempotentGraph S where
  toEquiv := nonzeroGreenRClassEquivNonzeroIdempotent S
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun a b ↦ by
    rw [nonzeroIdempotentGraph_adj, smPiGR_adj_mk_iff,
      (nonzeroGreenRClassEquivNonzeroIdempotent S).injective.ne_iff, ne_eq,
      not_congr Quotient.eq, greenRSetoidNonzero_r]
    refine and_congr_right fun _ ↦ ?_
    rw [exists_rightPrincipalIdeal_inter_iff_inverse]
    exact isZeroElem_mul_star_mul_mul_star_iff.not

@[simp] theorem smPiGRIsoNonzeroIdempotent_apply {S : Type*} [InverseSemigroup S]
    (u : NonzeroGreenRClass S) :
    smPiGRIsoNonzeroIdempotent S u = nonzeroGreenRClassEquivNonzeroIdempotent S u := by rfl

@[simp] theorem smPiGRIsoNonzeroIdempotent_symm_apply {S : Type*} [InverseSemigroup S]
    (e : NonzeroIdempotent S) :
    (smPiGRIsoNonzeroIdempotent S).symm e =
      Quotient.mk (greenRSetoidNonzero S) ⟨e.1, e.2.1⟩ := by rfl

/-- Every non-zero $\mathcal{R}$-class of an inverse semigroup $S$ is represented by a unique
non-zero idempotent $e \in E(S)$. -/
theorem existsUnique_nonzeroIdempotent_greenRClass {S : Type*} [InverseSemigroup S]
    (u : NonzeroGreenRClass S) :
    ∃! e : NonzeroIdempotent S, u = Quotient.mk (greenRSetoidNonzero S) ⟨e.1, e.2.1⟩ :=
  ⟨nonzeroGreenRClassEquivNonzeroIdempotent S u,
    ((nonzeroGreenRClassEquivNonzeroIdempotent S).left_inv u).symm,
    fun e he ↦ by rw [he]; exact ((nonzeroGreenRClassEquivNonzeroIdempotent S).right_inv e).symm⟩

/-- In $\mathbf{smPiG}_{\mathcal{R}}(S)$, the $\mathcal{R}$-classes of non-zero idempotents
$e, f$ are adjacent iff $e \ne f$ and $e f$ is not an absorbing zero. -/
theorem smPiGR_adj_idempotent_iff {S : Type*} [InverseSemigroup S]
    {e f : NonzeroIdempotent S} :
    (smPiGR S).Adj (Quotient.mk (greenRSetoidNonzero S) ⟨e.1, e.2.1⟩)
        (Quotient.mk (greenRSetoidNonzero S) ⟨f.1, f.2.1⟩) ↔
      e ≠ f ∧ ¬ IsZeroElem (e.1 * f.1) := by
  rw [← (smPiGRIsoNonzeroIdempotent S).map_adj_iff]
  simp only [← smPiGRIsoNonzeroIdempotent_symm_apply, RelIso.apply_symm_apply,
    nonzeroIdempotentGraph_adj]

/-- Zero-element specialization: in $\mathbf{smPiG}_{\mathcal{R}}(S)$ with absorbing zero $0$,
the $\mathcal{R}$-classes of non-zero idempotents $e, f$ are adjacent iff $e \ne f$ and
$e f \ne 0$. -/
theorem smPiGR_adj_idempotent_ne_zero_iff {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : NonzeroIdempotent S} :
    (smPiGR S).Adj (Quotient.mk (greenRSetoidNonzero S) ⟨e.1, e.2.1⟩)
        (Quotient.mk (greenRSetoidNonzero S) ⟨f.1, f.2.1⟩) ↔
      e ≠ f ∧ e.1 * f.1 ≠ 0 := by
  rw [smPiGR_adj_idempotent_iff, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

end NonzeroIdempotentsAndSkeletal

/-! ### 4. Completeness Without Zero -/

section NoZeroCompleteness

/-- If an inverse semigroup $S$ has no absorbing zero element, then
$\mathbf{mPiG}_{\mathcal{L}}(S)$ is complete. -/
theorem mPiGL_eq_top_of_noZero {S : Type*} [InverseSemigroup S]
    (hno : ∀ z : S, ¬ IsZeroElem z) : mPiGL S = ⊤ :=
  SimpleGraph.eq_top_iff_forall_ne_adj.mpr fun _ _ hxy ↦ mPiGL_adj_iff_inverse.mpr ⟨hxy, hno _⟩

/-- If an inverse semigroup $S$ has no absorbing zero element, then
$\mathbf{mPiG}_{\mathcal{R}}(S)$ is complete. -/
theorem mPiGR_eq_top_of_noZero {S : Type*} [InverseSemigroup S]
    (hno : ∀ z : S, ¬ IsZeroElem z) : mPiGR S = ⊤ :=
  SimpleGraph.eq_top_iff_forall_ne_adj.mpr fun _ _ hxy ↦ mPiGR_adj_iff_inverse.mpr ⟨hxy, hno _⟩

/-- If an inverse semigroup $S$ has no absorbing zero element, then
$\mathbf{smPiG}_{\mathcal{L}}(S)$ is complete. -/
theorem smPiGL_eq_top_of_noZero {S : Type*} [InverseSemigroup S]
    (hno : ∀ z : S, ¬ IsZeroElem z) : smPiGL S = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro u v huv
  rw [← (smPiGLIsoNonzeroIdempotent S).map_adj_iff, nonzeroIdempotentGraph_adj]
  exact ⟨(smPiGLIsoNonzeroIdempotent S).injective.ne huv, hno _⟩

/-- If an inverse semigroup $S$ has no absorbing zero element, then
$\mathbf{smPiG}_{\mathcal{R}}(S)$ is complete. -/
theorem smPiGR_eq_top_of_noZero {S : Type*} [InverseSemigroup S]
    (hno : ∀ z : S, ¬ IsZeroElem z) : smPiGR S = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro u v huv
  rw [← (smPiGRIsoNonzeroIdempotent S).map_adj_iff, nonzeroIdempotentGraph_adj]
  exact ⟨(smPiGRIsoNonzeroIdempotent S).injective.ne huv, hno _⟩

end NoZeroCompleteness

end Papers.arxiv_2509_15656
