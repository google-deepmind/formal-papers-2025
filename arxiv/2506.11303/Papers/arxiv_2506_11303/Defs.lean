module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Axial.JordanType

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Primitive Axes of Jordan Type $1/2$ and the Polynomials $Q_c$ and $P_c$

Foundational definitions, polynomial characterizations, eigenspace decomposition formulas, and
calculus identities for primitive axes of Jordan type $1/2$ in commutative nonassociative algebras
equipped with a Frobenius bilinear form over fields of characteristic $\ne 2$, formalizing Section 1
(Definitions and notation) and Section 2 of Yoav Segev, *Two axes in non-associative algebras with a
Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6).

## Main declarations

- `IsJordanHalfAxis`, `isJordanHalfAxis_iff`, `isJordanHalfAxis_iff_decomp_and_fusion`,
  `IsJordanHalfAxis.iSupIndep`
- `polyQ`, `polyQ_def`, `polyP`, `polyP_def`, `polyP_symm`
- `frobenius_eigenspace_eq_zero`, `axisProj_eq_frobenius`, `eq_frobenius_add_jordanParts`,
  `miyamoto_eq_frobenius_add_sub`, `frobenius_axes_symm`
- `axis_mul_assoc_of_mem_span_sup_zero`, `axis_mul_mul_of_mem_zero`, `axis_mul_zero_mul`
- `frobenius_self_eq_one_of_polyP_self_eq_zero`, `forall_polyQ_eq_zero_iff`, `polyP_self_left`,
  `isJordanHalfAxis_iff_forall_polyP_eq_zero`
- `jordanZeroPart_eq`, `jordanEtaPart_eq`
- Downstream decomposition, fusion, Miyamoto, and Frobenius calculus API:
  `parts_eq_zero_iff`, `eq_iff_parts_eq`, `jordan_decomp_unique_frobenius`, `axis_mul_eq`,
  `axis_mul_of_mem_zero`, `frobenius_axis_half_mul_half`, `frobenius_axis_zero_mul`,
  `half_mul_half_eq`, `frobenius_decomp`

## Source correspondence

- `Yoav261final.tex`:
  - Section 1, Definitions and notation 1.1 (lines 312–330):
    - Part (1) — `IsJordanHalfAxis`, `isJordanHalfAxis_iff_decomp_and_fusion`,
      `IsJordanHalfAxis.iSupIndep`
    - Part (3) — `axisProj_eq_frobenius`, `eq_frobenius_add_jordanParts`
    - Part (5) — `miyamoto_eq_frobenius_add_sub`
  - Section 2 (lines 440–600):
    - Equations defining $Q_c(x)$ and $P_c(x, y)$ (lines 444–451) — `polyQ`, `polyP`, `polyP_symm`
    - Lemma 2.1 (lines 456–466) — `frobenius_eigenspace_eq_zero`,
      `axisProj_eq_frobenius`, `eq_frobenius_add_jordanParts`
    - Lemma 2.2 (lines 469–486) — `axis_mul_assoc_of_mem_span_sup_zero`,
      `axis_mul_mul_of_mem_zero`, `axis_mul_zero_mul`
    - Lemma 2.3 (lines 488–578) — `frobenius_self_eq_one_of_polyP_self_eq_zero`,
      `forall_polyQ_eq_zero_iff`, `polyP_self_left`, `isJordanHalfAxis_iff_forall_polyP_eq_zero`
    - Lemma 2.4 (lines 583–600) — `jordanZeroPart_eq`, `jordanEtaPart_eq`
-/

public section

namespace Papers.arxiv_2506_11303

open AxialAlgebra

private lemma isScalarTower_of_comm {R M : Type*} [NonUnitalNonAssocCommRing M]
    [SMul R M] [SMulCommClass R M M] : IsScalarTower R M M :=
  ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩

private lemma ne_zero_of_bilin_self_eq_one {K A : Type*} [CommRing K] [Nontrivial K]
    [AddCommGroup A] [Module K A] {B : LinearMap.BilinForm K A} {c : A}
    (hcc : B c c = 1) : c ≠ 0 := by
  rintro rfl
  simp at hcc

private lemma self_mem_eigenspace_one_of_isIdempotentElem {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {c : A} (hc : IsIdempotentElem c) : c ∈ eigenspace K c 1 := by
  rw [mem_eigenspace_iff, hc.eq, one_smul]

/-! ### 1. Primitive axes of Jordan type $1/2$ -/

section JordanHalfAxis

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- An element `c : A` is a primitive axis of Jordan type $1/2$ with respect to a bilinear form
`B` if `c` is a primitive $\mathcal{J}(2^{-1})$-axis and $B(c, c) = 1$. -/
def IsJordanHalfAxis (B : LinearMap.BilinForm K A) (c : A) : Prop :=
  IsPrimitiveAxis (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).toFusionLaw c ∧
    B c c = 1

/-- Unfolding definition of `IsJordanHalfAxis`. -/
theorem isJordanHalfAxis_def (B : LinearMap.BilinForm K A) (c : A) :
    IsJordanHalfAxis B c ↔
      IsPrimitiveAxis (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).toFusionLaw c ∧
        B c c = 1 := by rfl

/-- Characterization of `IsJordanHalfAxis` as primitivity for $\mathcal{J}(2^{-1})$
together with normalization $B(c, c) = 1$. -/
theorem isJordanHalfAxis_iff {B : LinearMap.BilinForm K A} {c : A} :
    IsJordanHalfAxis B c ↔
      IsPrimitiveAxis (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).toFusionLaw c ∧
        B c c = 1 := by rfl

/-- Every primitive axis of Jordan type $1/2$ is a primitive $\mathcal{J}(2^{-1})$-axis. -/
theorem IsJordanHalfAxis.isPrimitiveAxis {B : LinearMap.BilinForm K A} {c : A}
    (hc : IsJordanHalfAxis B c) :
    IsPrimitiveAxis (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).toFusionLaw c :=
  hc.1

/-- Every primitive axis `c` of Jordan type $1/2$ has unit norm $B(c, c) = 1$. -/
theorem IsJordanHalfAxis.frobenius_self {B : LinearMap.BilinForm K A} {c : A}
    (hc : IsJordanHalfAxis B c) : B c c = 1 := hc.2

/-- Every primitive axis `c` of Jordan type $1/2$ is an idempotent element. -/
theorem IsJordanHalfAxis.isIdempotentElem {B : LinearMap.BilinForm K A} {c : A}
    (hc : IsJordanHalfAxis B c) : IsIdempotentElem c := hc.isPrimitiveAxis.isIdempotentElem

/-- Every primitive axis `c` of Jordan type $1/2$ satisfies $c^2 = c$. -/
theorem IsJordanHalfAxis.mul_self {B : LinearMap.BilinForm K A} {c : A}
    (hc : IsJordanHalfAxis B c) : c * c = c := hc.isPrimitiveAxis.mul_self

/-- Every primitive axis `c` of Jordan type $1/2$ is nonzero. -/
theorem IsJordanHalfAxis.ne_zero {B : LinearMap.BilinForm K A} {c : A}
    (hc : IsJordanHalfAxis B c) : c ≠ 0 := hc.isPrimitiveAxis.ne_zero

private lemma eigenspace_one_eq_span_of_sup_eq_top {c : A} (hc : IsIdempotentElem c)
    (hspan : (K ∙ c) ⊔ eigenspace K c 0 ⊔ eigenspace K c 2⁻¹ = ⊤) :
    eigenspace K c 1 = K ∙ c := by
  have hle : (K ∙ c) ≤ eigenspace K c 1 :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (self_mem_eigenspace_one_of_isIdempotentElem hc))
  refine le_antisymm (fun x hx ↦ ?_) hle
  have htop : x ∈ (K ∙ c) ⊔ (eigenspace K c 0 ⊔ eigenspace K c 2⁻¹) := by
    rw [← sup_assoc, hspan]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp htop
  have hv_mem : v ∈ eigenspaceSum K c {0, (2⁻¹ : K)} := by
    rwa [eigenspaceSum_insert, eigenspaceSum_singleton]
  have hv1 : v ∈ eigenspaceSum K c {1} := by
    rw [eigenspaceSum_singleton]
    have hsub : u + v - u ∈ eigenspace K c 1 := Submodule.sub_mem _ hx (hle hu)
    rwa [add_sub_cancel_left] at hsub
  have hdisj : Disjoint ({(1 : K)} : Set K) {0, (2⁻¹ : K)} := by
    simp [one_ne_zero, two_inv_ne_one.symm]
  have hv0 : v = 0 := (disjoint_eigenspaceSum hdisj).le_bot ⟨hv1, hv_mem⟩
  rwa [hv0, add_zero]

/-- Direct-sum independence of the three subspaces $K c$, $A_0(c)$, and $A_{1/2}(c)$ for any
primitive axis `c` of Jordan type $1/2$. -/
theorem IsJordanHalfAxis.iSupIndep {B : LinearMap.BilinForm K A} {c : A}
    (hc : IsJordanHalfAxis B c) :
    _root_.iSupIndep ![K ∙ c, eigenspace K c 0, eigenspace K c 2⁻¹] := by
  let f : Fin 3 → K := ![1, 0, 2⁻¹]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (one_ne_zero hij)
    · exact False.elim (two_inv_ne_one hij.symm)
    · exact False.elim (one_ne_zero hij.symm)
    · rfl
    · exact False.elim (two_inv_ne_zero hij.symm)
    · exact False.elim (two_inv_ne_one hij)
    · exact False.elim (two_inv_ne_zero hij)
    · rfl
  have hind : _root_.iSupIndep (fun i : Fin 3 ↦ eigenspace K c (f i)) :=
    (eigenspace_iSupIndep (K := K) c).comp hfinj
  have hfun : (fun i : Fin 3 ↦ eigenspace K c (f i)) =
      ![K ∙ c, eigenspace K c 0, eigenspace K c 2⁻¹] := by
    funext i
    fin_cases i
    · exact hc.isPrimitiveAxis.eigenspace_one
    · rfl
    · rfl
  rwa [hfun] at hind

/-- Direct characterization of `IsJordanHalfAxis` in terms of idempotence, the
decomposition $A = K c \oplus A_0(c) \oplus A_{1/2}(c)$, normalization $B(c, c) = 1$, and the
three fusion inclusions for $A_0(c)$ and $A_{1/2}(c)$. -/
theorem isJordanHalfAxis_iff_decomp_and_fusion {B : LinearMap.BilinForm K A} {c : A} :
    IsJordanHalfAxis B c ↔
      IsIdempotentElem c ∧
      (K ∙ c) ⊔ eigenspace K c 0 ⊔ eigenspace K c 2⁻¹ = ⊤ ∧
      B c c = 1 ∧
      (∀ x₀ ∈ eigenspace K c 0, ∀ y₀ ∈ eigenspace K c 0, x₀ * y₀ ∈ eigenspace K c 0) ∧
      (∀ x₀ ∈ eigenspace K c 0, ∀ x₂ ∈ eigenspace K c 2⁻¹, x₀ * x₂ ∈ eigenspace K c 2⁻¹) ∧
      (∀ x₂ ∈ eigenspace K c 2⁻¹, ∀ y₂ ∈ eigenspace K c 2⁻¹,
        x₂ * y₂ ∈ (K ∙ c) ⊔ eigenspace K c 0) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  constructor
  · intro hc
    have hp := hc.isPrimitiveAxis
    have hsum : eigenspaceSum K c
        (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).carrier =
          (K ∙ c) ⊔ eigenspace K c 0 ⊔ eigenspace K c 2⁻¹ := by
      rw [jordanFusionLaw_carrier, eigenspaceSum_insert, eigenspaceSum_insert,
        eigenspaceSum_singleton, hp.eigenspace_one, sup_assoc]
    refine ⟨hc.isIdempotentElem, hsum ▸ hp.eigenspaceSum_eq_top, hc.frobenius_self,
      fun x₀ hx₀ y₀ hy₀ ↦ ?_, fun x₀ hx₀ x₂ hx₂ ↦ ?_, fun x₂ hx₂ y₂ hy₂ ↦ ?_⟩
    · simpa only [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton] using
        hp.mul_mem_eigenspaceSum (by simp) (by simp) hx₀ hy₀
    · simpa only [jordanFusionLaw_star_zero_eta, eigenspaceSum_singleton] using
        hp.mul_mem_eigenspaceSum (by simp) (by simp) hx₀ hx₂
    · have hm := hp.mul_mem_eigenspaceSum (by simp) (by simp) hx₂ hy₂
      rwa [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert, eigenspaceSum_singleton,
        hp.eigenspace_one] at hm
  · rintro ⟨hc_idem, hspan, hcc, h00, h02, h22⟩
    have hc0 : c ≠ 0 := ne_zero_of_bilin_self_eq_one hcc
    have heig1 : eigenspace K c 1 = K ∙ c := eigenspace_one_eq_span_of_sup_eq_top hc_idem hspan
    have hsum_top : eigenspaceSum K c
        (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).carrier = ⊤ := by
      rw [jordanFusionLaw_carrier, eigenspaceSum_insert, eigenspaceSum_insert,
        eigenspaceSum_singleton, heig1, ← sup_assoc, hspan]
    refine ⟨isPrimitiveAxis_iff.mpr ⟨by simp, hc0, hc_idem.eq, heig1, hsum_top,
      fun μ hμ ν hν x hx y hy ↦ ?_⟩, hcc⟩
    simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
    rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl
    · simp only [jordanFusionLaw_star_one_one, eigenspaceSum_singleton, heig1] at hx hy ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_mul_assoc, mul_smul_comm, hc_idem.eq, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨r * s, rfl⟩
    · simp only [jordanFusionLaw_star_one_zero, eigenspaceSum_empty, Submodule.mem_bot, heig1]
        at hx ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_mul_assoc, (mem_eigenspace_iff K).mp hy, zero_smul, smul_zero]
    · simp only [jordanFusionLaw_star_one_eta, eigenspaceSum_singleton, heig1] at hx ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_mul_assoc, (mem_eigenspace_iff K).mp hy]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ _ hy)
    · simp only [jordanFusionLaw_star_zero_one, eigenspaceSum_empty, Submodule.mem_bot, heig1]
        at hy ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [mul_smul_comm, mul_comm x c, (mem_eigenspace_iff K).mp hx, zero_smul, smul_zero]
    · simpa only [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton] using h00 x hx y hy
    · simpa only [jordanFusionLaw_star_zero_eta, eigenspaceSum_singleton] using h02 x hx y hy
    · simp only [jordanFusionLaw_star_eta_one, eigenspaceSum_singleton, heig1] at hy ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [mul_smul_comm, mul_comm x c, (mem_eigenspace_iff K).mp hx]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ _ hx)
    · simpa only [jordanFusionLaw_star_eta_zero, eigenspaceSum_singleton] using
        mul_comm x y ▸ h02 y hy x hx
    · simp only [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert, eigenspaceSum_singleton, heig1]
      exact h22 x hx y hy

end JordanHalfAxis

/-! ### 2. The polynomials $Q_c(x)$ and $P_c(x, y)$ -/

section PolyQBasic

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]

/-- The linear operator $Q_c(x) = c(c x) - 2^{-1}(c x + B(c, x) c)$ associated to an element
`c : A` and bilinear form `B`. -/
def polyQ (B : LinearMap.BilinForm K A) (c x : A) : A :=
  c * (c * x) - (2⁻¹ : K) • (c * x + B c x • c)

/-- Explicit formula for `polyQ`. -/
theorem polyQ_def (B : LinearMap.BilinForm K A) (c x : A) :
    polyQ B c x = c * (c * x) - (2⁻¹ : K) • (c * x + B c x • c) := by rfl

@[simp, grind =] theorem polyQ_zero (B : LinearMap.BilinForm K A) (c : A) :
    polyQ B c 0 = 0 := by simp [polyQ_def]

@[simp, grind =] theorem polyQ_add (B : LinearMap.BilinForm K A) (c x y : A) :
    polyQ B c (x + y) = polyQ B c x + polyQ B c y := by
  simp only [polyQ_def, mul_add, map_add, add_smul, smul_add]
  abel

@[simp, grind =] theorem polyQ_neg (B : LinearMap.BilinForm K A) (c x : A) :
    polyQ B c (-x) = -polyQ B c x := by
  rw [polyQ_def, polyQ_def, mul_neg, mul_neg, map_neg, neg_smul, smul_add, smul_add, smul_neg,
    smul_neg]
  abel

@[simp, grind =] theorem polyQ_sub (B : LinearMap.BilinForm K A) (c x y : A) :
    polyQ B c (x - y) = polyQ B c x - polyQ B c y := by
  rw [sub_eq_add_neg, polyQ_add, polyQ_neg, sub_eq_add_neg]

end PolyQBasic

section PolyQSMul

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

@[simp, grind =] theorem polyQ_smul (B : LinearMap.BilinForm K A) (c : A) (r : K) (x : A) :
    polyQ B c (r • x) = r • polyQ B c x := by
  simp only [polyQ_def, mul_smul_comm, map_smul, smul_eq_mul, mul_smul, smul_add, smul_sub,
    smul_comm (2⁻¹ : K) r]

end PolyQSMul

section PolyPBasic

variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]

/-- The symmetric bilinear map
$P_c(x, y) = 4(c x)(c y) - B(c, y) c x - (c y) x - B(c, x) c y - (c x) y - B(c, x y) c + c(x y)$
associated to an element `c : A` and bilinear form `B`. -/
def polyP (B : LinearMap.BilinForm K A) (c x y : A) : A :=
  (4 : K) • ((c * x) * (c * y)) - B c y • (c * x) - (c * y) * x - B c x • (c * y) -
    (c * x) * y - B c (x * y) • c + c * (x * y)

/-- Explicit formula for `polyP`. -/
theorem polyP_def (B : LinearMap.BilinForm K A) (c x y : A) :
    polyP B c x y =
      (4 : K) • ((c * x) * (c * y)) - B c y • (c * x) - (c * y) * x - B c x • (c * y) -
        (c * x) * y - B c (x * y) • c + c * (x * y) := by rfl

/-- Symmetry $P_c(x, y) = P_c(y, x)$ in `(x, y)` for any commutative nonassociative algebra `A`. -/
theorem polyP_symm (B : LinearMap.BilinForm K A) (c x y : A) :
    polyP B c x y = polyP B c y x := by
  simp only [polyP_def, mul_comm (c * y) (c * x), mul_comm y x]
  abel

@[simp, grind =] theorem polyP_zero_left (B : LinearMap.BilinForm K A) (c y : A) :
    polyP B c 0 y = 0 := by simp [polyP_def]

@[simp, grind =] theorem polyP_zero_right (B : LinearMap.BilinForm K A) (c x : A) :
    polyP B c x 0 = 0 := by rw [polyP_symm, polyP_zero_left]

@[simp, grind =] theorem polyP_add_left (B : LinearMap.BilinForm K A) (c x₁ x₂ y : A) :
    polyP B c (x₁ + x₂) y = polyP B c x₁ y + polyP B c x₂ y := by
  simp only [polyP_def, mul_add, add_mul, map_add, add_smul, smul_add]
  abel

@[simp, grind =] theorem polyP_add_right (B : LinearMap.BilinForm K A) (c x y₁ y₂ : A) :
    polyP B c x (y₁ + y₂) = polyP B c x y₁ + polyP B c x y₂ := by
  rw [polyP_symm, polyP_add_left, polyP_symm B c y₁ x, polyP_symm B c y₂ x]

@[simp, grind =] theorem polyP_neg_left (B : LinearMap.BilinForm K A) (c x y : A) :
    polyP B c (-x) y = -polyP B c x y := by
  simp only [polyP_def, mul_neg, neg_mul, map_neg, neg_smul, smul_neg]
  abel

@[simp, grind =] theorem polyP_neg_right (B : LinearMap.BilinForm K A) (c x y : A) :
    polyP B c x (-y) = -polyP B c x y := by
  rw [polyP_symm, polyP_neg_left, polyP_symm]

@[simp, grind =] theorem polyP_sub_left (B : LinearMap.BilinForm K A) (c x₁ x₂ y : A) :
    polyP B c (x₁ - x₂) y = polyP B c x₁ y - polyP B c x₂ y := by
  rw [sub_eq_add_neg, polyP_add_left, polyP_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem polyP_sub_right (B : LinearMap.BilinForm K A) (c x y₁ y₂ : A) :
    polyP B c x (y₁ - y₂) = polyP B c x y₁ - polyP B c x y₂ := by
  rw [sub_eq_add_neg, polyP_add_right, polyP_neg_right, sub_eq_add_neg]

end PolyPBasic

section PolyPSMul

variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
  [SMulCommClass K A A]

@[simp, grind =] theorem polyP_smul_left (B : LinearMap.BilinForm K A) (c : A) (r : K) (x y : A) :
    polyP B c (r • x) y = r • polyP B c x y := by
  have := isScalarTower_of_comm (R := K) (M := A)
  simp only [polyP_def, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_smul,
    smul_sub, smul_add, smul_comm (4 : K) r, smul_comm (B c y) r]

@[simp, grind =] theorem polyP_smul_right (B : LinearMap.BilinForm K A) (c : A) (r : K) (x y : A) :
    polyP B c x (r • y) = r • polyP B c x y := by
  rw [polyP_symm, polyP_smul_left, polyP_symm]

end PolyPSMul

/-! ### 3. Orthogonality of eigenspaces, Frobenius projections, and Miyamoto decomposition -/

section FrobeniusSymm

/-- Symmetry $B(x, y) = B(y, x)$ of any Frobenius bilinear form `B`. -/
theorem frobenius_symm {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
    [Module K A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) (x y : A) :
    B x y = B y x := hB.isSymm.eq x y

/-- Right-to-left associativity $B(x, y z) = B(x y, z)$ of any Frobenius bilinear form `B`. -/
theorem frobenius_mul_right {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
    [Module K A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) (x y z : A) :
    B x (y * z) = B (x * y) z := (hB.mul_left x y z).symm

end FrobeniusSymm

section OrthogonalityAndEigenMul

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

/-- Distinct eigenspaces $A_\mu(z)$ and $A_\delta(z)$ ($\delta \ne \mu$) of any element `z : A`
are orthogonal with respect to any Frobenius form `B`. -/
theorem frobenius_eigenspace_eq_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {z x y : A} {μ δ : K} (hδμ : δ ≠ μ)
    (hx : x ∈ eigenspace K z μ) (hy : y ∈ eigenspace K z δ) : B x y = 0 :=
  frobenius_orthogonal_eigenspace hB hδμ.symm hx hy

/-- Left multiplication by `a` annihilates $A_0(a)$: $a x_0 = 0$. -/
theorem axis_mul_of_mem_zero {a x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) : a * x₀ = 0 := by
  simpa using (mem_eigenspace_iff K).mp hx₀

/-- Right multiplication by `a` annihilates $A_0(a)$: $x_0 a = 0$. -/
theorem mul_axis_of_mem_zero {a x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) : x₀ * a = 0 :=
  mul_comm x₀ a ▸ axis_mul_of_mem_zero hx₀

/-- Left multiplication by `a` scales $A_{1/2}(a)$ by $2^{-1}$: $a x_{1/2} = 2^{-1} x_{1/2}$. -/
theorem axis_mul_of_mem_half {a x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    a * x₂ = (2⁻¹ : K) • x₂ := (mem_eigenspace_iff K).mp hx₂

/-- Right multiplication by `a` scales $A_{1/2}(a)$ by $2^{-1}$: $x_{1/2} a = 2^{-1} x_{1/2}$. -/
theorem mul_axis_of_mem_half {a x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    x₂ * a = (2⁻¹ : K) • x₂ := mul_comm x₂ a ▸ axis_mul_of_mem_half hx₂

/-- Frobenius pairing identity $B(a, x_{1/2} y) = 2^{-1} B(x_{1/2}, y)$ for $x_{1/2} \in A_{1/2}(a)$
and any $y \in A$ (in particular for $y = y_{1/2} \in A_{1/2}(a)$). -/
theorem frobenius_axis_half_mul_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a x₂ y₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B a (x₂ * y₂) = 2⁻¹ * B x₂ y₂ := by
  rw [← hB.mul_left a x₂ y₂, axis_mul_of_mem_half hx₂, LinearMap.map_smul₂, smul_eq_mul]

/-- Frobenius pairing identity $B(a, x_0 y) = 0$ for $x_0 \in A_0(a)$ and any $y \in A$. -/
theorem frobenius_axis_zero_mul {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a x₀ y : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    B a (x₀ * y) = 0 := by
  rw [← hB.mul_left a x₀ y, axis_mul_of_mem_zero hx₀, map_zero, LinearMap.zero_apply]

end OrthogonalityAndEigenMul

section DecompAndSeress

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- For a Frobenius form `B` and a primitive axis `a` of Jordan type $1/2$, the axis projection
functional $\varphi_a(x)$ coincides with the Frobenius pairing $B(a, x)$. -/
theorem axisProj_eq_frobenius {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    axisProj ha.isPrimitiveAxis x = B a x := by
  have h := frobenius_axis_apply hB ha.isPrimitiveAxis x
  rw [ha.frobenius_self, mul_one] at h
  exact h.symm

/-- Symmetry $\varphi_a(b) = B(a, b) = B(b, a) = \varphi_b(a)$ of Frobenius pairings for two
primitive axes `a` and `b` of Jordan type $1/2$. -/
theorem frobenius_axes_symm {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    B a b = B b a :=
  (axisProj_eq_frobenius hB ha b).symm.trans <|
    (axisProj_symm ha.isPrimitiveAxis hb.isPrimitiveAxis).trans (axisProj_eq_frobenius hB hb a)

/-- Decomposition $x = B(a, x) a + x_0 + x_{1/2}$ of every element `x : A` along a primitive axis
`a` of Jordan type $1/2$ under a Frobenius form `B`. -/
theorem eq_frobenius_add_jordanParts {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    x = B a x • a + jordanZeroPart ha.isPrimitiveAxis x +
      jordanEtaPart ha.isPrimitiveAxis x := by
  rw [← axisProj_eq_frobenius hB ha x]
  exact eq_axisProj_add_jordanParts ha.isPrimitiveAxis x

/-- Action $\tau_a(x) = B(a, x) a + x_0 - x_{1/2}$ of the Miyamoto involution associated to a
primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B`. -/
theorem miyamoto_eq_frobenius_add_sub {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    miyamoto ha.isPrimitiveAxis x =
      B a x • a + jordanZeroPart ha.isPrimitiveAxis x -
        jordanEtaPart ha.isPrimitiveAxis x := by
  have hp := ha.isPrimitiveAxis
  have hpos_a : a ∈ posSubspace (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one) a := by
    rw [posSubspace_def]
    exact mem_eigenspaceSum_of_mem K (by simp) hp.self_mem_eigenspace_one
  have hpos_0 : jordanZeroPart hp x ∈
      posSubspace (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one) a := by
    rw [posSubspace_def]
    exact mem_eigenspaceSum_of_mem K (by simp) (jordanZeroPart_mem hp x)
  have hneg_half : jordanEtaPart hp x ∈
      negSubspace (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one) a := by
    rw [negSubspace_def]
    exact mem_eigenspaceSum_of_mem K (by simp) (jordanEtaPart_mem hp x)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha x]
  rw [map_add, map_add, map_smul, miyamoto_apply_of_mem_posSubspace hp hpos_a,
    miyamoto_apply_of_mem_posSubspace hp hpos_0,
    miyamoto_apply_of_mem_negSubspace hp hneg_half, sub_eq_add_neg]

/-! ### 4. Seress's lemma for Jordan type $1/2$ axes -/

/-- Left multiplication by `a` commutes with left multiplication by any $y_0 \in A_0(a)$:
$a (y_0 x) = y_0 (a x)$. -/
theorem axis_mul_zero_mul {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) (x : A) :
    a * (y₀ * x) = y₀ * (a * x) :=
  seress_lemma_jordanFusionLaw ha.isPrimitiveAxis hy₀ x

/-- Associativity $a (x y_0) = (a x) y_0$ for any $x \in A$ and $y_0 \in A_0(a)$. -/
theorem axis_mul_mul_of_mem_zero {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    a * (x * y₀) = (a * x) * y₀ := by
  rw [mul_comm x y₀, axis_mul_zero_mul ha hy₀ x, mul_comm]

/-- Seress's associativity identity $a (x y) = (a x) y$ for all $x \in A$ and
$y \in K a \sqcup A_0(a)$ along a primitive axis `a` of Jordan type $1/2$. -/
theorem axis_mul_assoc_of_mem_span_sup_zero {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) (x : A) {y : A}
    (hy : y ∈ (K ∙ a) ⊔ eigenspace K a 0) : a * (x * y) = (a * x) * y := by
  obtain ⟨u, hu, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    mul_comm x a, mul_comm (a * x) a, axis_mul_mul_of_mem_zero ha x hy₀]

end DecompAndSeress

/-! ### 5. Characterization of axes via $Q_c$ and $P_c$ -/

section LemmaQPPart1

/-- For a nonzero idempotent `c : A` (following the standard convention in axial algebra theory that
idempotents are nonzero) over a field `K` of characteristic $\ne 3$, vanishing $P_c(c, c) = 0$
implies $B(c, c) = 1$. -/
theorem frobenius_self_eq_one_of_polyP_self_eq_zero {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {B : LinearMap.BilinForm K A}
    {c : A} (hc : IsIdempotentElem c) (hc0 : c ≠ 0) (hchar3 : ringChar K ≠ 3)
    (hP : polyP B c c c = 0) : B c c = 1 := by
  have hP_eval : polyP B c c c = ((3 : K) * (1 - B c c)) • c := by
    rw [polyP_def, hc.eq, hc.eq]
    module
  rw [hP_eval] at hP
  have h3ne0 : (3 : K) ≠ 0 := by
    intro h3
    have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).mp (by exact_mod_cast h3)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3c
    · exact CharP.ringChar_ne_one h1
    · exact hchar3 h3c
  have hsc : (3 : K) * (1 - B c c) = 0 := (smul_eq_zero.mp hP).resolve_right hc0
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_left h3ne0)).symm

end LemmaQPPart1

section LemmaQPParts23

/-- Over a field `K` of characteristic $\ne 2$ equipped with a Frobenius form `B`, a nonzero
idempotent `c : A` (under the standard convention that idempotents are nonzero) satisfies
$Q_c(x) = 0$ for all $x \in A$ if and only if $A = K c \oplus A_0(c) \oplus A_{1/2}(c)$ and
$B(c, c) = 1$. -/
theorem forall_polyQ_eq_zero_iff {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {c : A}
    (hc : IsIdempotentElem c) (hc0 : c ≠ 0) :
    (∀ x : A, polyQ B c x = 0) ↔
      ((K ∙ c) ⊔ eigenspace K c 0 ⊔ eigenspace K c 2⁻¹ = ⊤ ∧ B c c = 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  constructor
  · intro hQ
    have hcc : B c c = 1 := by
      have hQc := hQ c
      have hQc_eq : polyQ B c c = (2⁻¹ * (1 - B c c)) • c := by
        rw [polyQ_def, hc.eq, hc.eq]
        calc c - (2⁻¹ : K) • (c + B c c • c)
            = (1 - 2⁻¹ * (1 + B c c)) • c := by module
          _ = (2⁻¹ * (1 - B c c)) • c := by congr 1; field_simp; ring
      rw [hQc_eq] at hQc
      have hsc := (smul_eq_zero.mp hQc).resolve_right hc0
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_left two_inv_ne_zero)).symm
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, hcc⟩
    have hccx : c * (c * x) = (2⁻¹ : K) • (c * x + B c x • c) :=
      sub_eq_zero.mp (polyQ_def B c x ▸ hQ x)
    let u₀ : A := x - (2 : K) • (c * x) + B c x • c
    let u₂ : A := (2 : K) • (c * x) - (2 : K) • (B c x • c)
    have hu₀ : u₀ ∈ eigenspace K c 0 := by
      rw [mem_eigenspace_iff, zero_smul]
      dsimp only [u₀]
      simp only [mul_add, mul_sub, mul_smul_comm, hc.eq, hccx, smul_smul,
        mul_inv_cancel₀ h2, one_smul]
      abel
    have hu₂ : u₂ ∈ eigenspace K c 2⁻¹ := by
      rw [mem_eigenspace_iff]
      dsimp only [u₂]
      simp only [mul_sub, mul_smul_comm, hc.eq, hccx, smul_add, smul_sub, smul_smul, ← mul_assoc,
        mul_inv_cancel₀ h2, inv_mul_cancel₀ h2, one_mul, one_smul]
      module
    have hsum : x = (B c x • c + u₀) + u₂ := by dsimp only [u₀, u₂]; module
    rw [hsum]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨B c x, rfl⟩) hu₀) hu₂
  · rintro ⟨hspan, hcc⟩ x
    have hc1 : c ∈ eigenspace K c 1 := self_mem_eigenspace_one_of_isIdempotentElem hc
    have hQc : polyQ B c c = 0 := by
      rw [polyQ_def, hc.eq, hc.eq, hcc, one_smul, ← two_smul K c, smul_smul,
        inv_mul_cancel₀ h2, one_smul, sub_self]
    have htop : x ∈ ((K ∙ c) ⊔ eigenspace K c 0) ⊔ eigenspace K c 2⁻¹ := hspan ▸ Submodule.mem_top
    obtain ⟨u, hu, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp htop
    obtain ⟨v, hv, x₀, hx₀, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hQ0 : polyQ B c x₀ = 0 := by
      have hcx₀ : c * x₀ = 0 := axis_mul_of_mem_zero hx₀
      have hBx₀ : B c x₀ = 0 := frobenius_orthogonal_eigenspace hB one_ne_zero hc1 hx₀
      rw [polyQ_def, hcx₀, hBx₀, mul_zero, zero_smul, add_zero, smul_zero, sub_self]
    have hQ2 : polyQ B c x₂ = 0 := by
      have hcx₂ : c * x₂ = (2⁻¹ : K) • x₂ := axis_mul_of_mem_half hx₂
      have hBx₂ : B c x₂ = 0 := frobenius_orthogonal_eigenspace hB two_inv_ne_one.symm hc1 hx₂
      rw [polyQ_def, hcx₂, mul_smul_comm, hcx₂, hBx₂, zero_smul, add_zero, sub_self]
    rw [polyQ_add, polyQ_add, polyQ_smul, hQc, hQ0, hQ2, smul_zero, add_zero, add_zero]

/-- For a Frobenius form `B` and an idempotent `c : A` satisfying $B(c, c) = 1$ over a field of
characteristic $\ne 2$, $P_c(c, y) = 4 Q_c(y)$ holds for every $y \in A$. -/
theorem polyP_self_left {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {c : A} (hc : IsIdempotentElem c) (hcc : B c c = 1) (y : A) :
    polyP B c c y = (4 : K) • polyQ B c y := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hBccy : B c (c * y) = B c y := by rw [← hB.mul_left c c y, hc.eq]
  rw [polyP_def, polyQ_def, hc.eq, mul_comm (c * y) c, hcc, hBccy, one_smul]
  calc (4 : K) • (c * (c * y)) - B c y • c - c * (c * y) - c * y - c * y -
        B c y • c + c * (c * y)
      = (4 : K) • (c * (c * y)) - (2 : K) • (c * y + B c y • c) := by module
    _ = (4 : K) • (c * (c * y) - (2⁻¹ : K) • (c * y + B c y • c)) := by
        rw [smul_sub, smul_smul, show (4 : K) * 2⁻¹ = 2 by field_simp; ring]

/-- Symmetric companion $P_c(x, c) = 4 Q_c(x)$ for a Frobenius form `B` and an idempotent `c : A`
with $B(c, c) = 1$. -/
theorem polyP_self_right {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {c : A} (hc : IsIdempotentElem c) (hcc : B c c = 1) (x : A) :
    polyP B c x c = (4 : K) • polyQ B c x := by
  rw [polyP_symm, polyP_self_left hB hc hcc x]

private lemma polyP_zero_zero_eq {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {c x₀ y₀ : A} (hc : IsIdempotentElem c)
    (hx₀ : x₀ ∈ eigenspace K c 0) (hy₀ : y₀ ∈ eigenspace K c 0) :
    polyP B c x₀ y₀ = c * (x₀ * y₀) := by
  have hc1 : c ∈ eigenspace K c 1 := self_mem_eigenspace_one_of_isIdempotentElem hc
  have hcx : c * x₀ = 0 := axis_mul_of_mem_zero hx₀
  have hcy : c * y₀ = 0 := axis_mul_of_mem_zero hy₀
  have hBx : B c x₀ = 0 := frobenius_orthogonal_eigenspace hB one_ne_zero hc1 hx₀
  have hBy : B c y₀ = 0 := frobenius_orthogonal_eigenspace hB one_ne_zero hc1 hy₀
  have hBxy : B c (x₀ * y₀) = 0 := frobenius_axis_zero_mul hB hx₀
  simp [polyP_def, hcx, hcy, hBx, hBy, hBxy]

private lemma polyP_zero_half_eq {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {c x₀ y₂ : A}
    (hc : IsIdempotentElem c) (hx₀ : x₀ ∈ eigenspace K c 0)
    (hy₂ : y₂ ∈ eigenspace K c 2⁻¹) :
    polyP B c x₀ y₂ = c * (x₀ * y₂) - (2⁻¹ : K) • (x₀ * y₂) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hc1 : c ∈ eigenspace K c 1 := self_mem_eigenspace_one_of_isIdempotentElem hc
  have hcx : c * x₀ = 0 := axis_mul_of_mem_zero hx₀
  have hcy : c * y₂ = (2⁻¹ : K) • y₂ := axis_mul_of_mem_half hy₂
  have hBx : B c x₀ = 0 := frobenius_orthogonal_eigenspace hB one_ne_zero hc1 hx₀
  have hBy : B c y₂ = 0 := frobenius_orthogonal_eigenspace hB two_inv_ne_one.symm hc1 hy₂
  have hBxy : B c (x₀ * y₂) = 0 := frobenius_axis_zero_mul hB hx₀
  simp only [polyP_def, hcx, hcy, hBx, hBy, hBxy, zero_mul, smul_zero, zero_smul,
    smul_mul_assoc, mul_comm y₂ x₀]
  abel

private lemma polyP_half_half_eq {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {c x₂ y₂ : A}
    (hc : IsIdempotentElem c) (hx₂ : x₂ ∈ eigenspace K c 2⁻¹)
    (hy₂ : y₂ ∈ eigenspace K c 2⁻¹) :
    polyP B c x₂ y₂ = c * (x₂ * y₂) - B c (x₂ * y₂) • c := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hc1 : c ∈ eigenspace K c 1 := self_mem_eigenspace_one_of_isIdempotentElem hc
  have hcx : c * x₂ = (2⁻¹ : K) • x₂ := axis_mul_of_mem_half hx₂
  have hcy : c * y₂ = (2⁻¹ : K) • y₂ := axis_mul_of_mem_half hy₂
  have hBx : B c x₂ = 0 := frobenius_orthogonal_eigenspace hB two_inv_ne_one.symm hc1 hx₂
  have hBy : B c y₂ = 0 := frobenius_orthogonal_eigenspace hB two_inv_ne_one.symm hc1 hy₂
  simp only [polyP_def, hcx, hcy, hBx, hBy, smul_mul_assoc, mul_smul_comm,
    mul_comm y₂ x₂, smul_smul, zero_mul, zero_smul,
    show (4 : K) * (2⁻¹ * 2⁻¹) = 1 by field_simp; ring, one_smul]
  calc x₂ * y₂ - 0 - (2⁻¹ : K) • (x₂ * y₂) - 0 - (2⁻¹ : K) • (x₂ * y₂) -
        B c (x₂ * y₂) • c + c * (x₂ * y₂)
      = (1 - 2⁻¹ - 2⁻¹ : K) • (x₂ * y₂) + (c * (x₂ * y₂) - B c (x₂ * y₂) • c) := by module
    _ = c * (x₂ * y₂) - B c (x₂ * y₂) • c := by
        rw [show (1 - 2⁻¹ - 2⁻¹ : K) = 0 by field_simp; ring, zero_smul, zero_add]

/-- Polynomial characterization of primitive axes of Jordan type $1/2$: for a Frobenius form `B`
and an idempotent `c : A` satisfying $B(c, c) = 1$, `c` is a primitive axis of Jordan type $1/2$
if and only if $P_c(x, y) = 0$ for all $x, y \in A$. -/
theorem isJordanHalfAxis_iff_forall_polyP_eq_zero {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {c : A}
    (hc : IsIdempotentElem c) (hcc : B c c = 1) :
    IsJordanHalfAxis B c ↔ ∀ x y : A, polyP B c x y = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hc0 : c ≠ 0 := ne_zero_of_bilin_self_eq_one hcc
  constructor
  · intro hax x y
    obtain ⟨-, hspan, -, h00, h02, h22⟩ := isJordanHalfAxis_iff_decomp_and_fusion.mp hax
    have hQ : ∀ z : A, polyQ B c z = 0 := (forall_polyQ_eq_zero_iff hB hc hc0).mpr ⟨hspan, hcc⟩
    have hPc_left : ∀ z : A, polyP B c c z = 0 := fun z ↦ by
      rw [polyP_self_left hB hc hcc z, hQ z, smul_zero]
    have hPc_right : ∀ z : A, polyP B c z c = 0 := fun z ↦ by
      rw [polyP_symm, hPc_left z]
    have hmem_x : x ∈ ((K ∙ c) ⊔ eigenspace K c 0) ⊔ eigenspace K c 2⁻¹ :=
      hspan ▸ Submodule.mem_top
    have hmem_y : y ∈ ((K ∙ c) ⊔ eigenspace K c 0) ⊔ eigenspace K c 2⁻¹ :=
      hspan ▸ Submodule.mem_top
    obtain ⟨ux, hux, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hmem_x
    obtain ⟨vx, hvx, x₀, hx₀, rfl⟩ := Submodule.mem_sup.mp hux
    obtain ⟨rx, rfl⟩ := Submodule.mem_span_singleton.mp hvx
    obtain ⟨uy, huy, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hmem_y
    obtain ⟨vy, hvy, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp huy
    obtain ⟨ry, rfl⟩ := Submodule.mem_span_singleton.mp hvy
    have hP00 : polyP B c x₀ y₀ = 0 := by
      rw [polyP_zero_zero_eq hB hc hx₀ hy₀, axis_mul_of_mem_zero (h00 x₀ hx₀ y₀ hy₀)]
    have hP02 : polyP B c x₀ y₂ = 0 := by
      rw [polyP_zero_half_eq hB hc hx₀ hy₂, axis_mul_of_mem_half (h02 x₀ hx₀ y₂ hy₂), sub_self]
    have hP20 : polyP B c x₂ y₀ = 0 := by
      rw [polyP_symm, polyP_zero_half_eq hB hc hy₀ hx₂,
        axis_mul_of_mem_half (h02 y₀ hy₀ x₂ hx₂), sub_self]
    have hP22 : polyP B c x₂ y₂ = 0 := by
      rw [polyP_half_half_eq hB hc hx₂ hy₂]
      obtain ⟨w, hw, z₀, hz₀, hprod⟩ := Submodule.mem_sup.mp (h22 x₂ hx₂ y₂ hy₂)
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hcz₀ : c * z₀ = 0 := axis_mul_of_mem_zero hz₀
      have hBz₀ : B c z₀ = 0 := frobenius_orthogonal_eigenspace hB one_ne_zero
        (self_mem_eigenspace_one_of_isIdempotentElem hc) hz₀
      rw [← hprod, mul_add, mul_smul_comm, hc.eq, hcz₀, add_zero,
        map_add, map_smul, hcc, smul_eq_mul, mul_one, hBz₀, add_zero, sub_self]
    simp only [polyP_add_left, polyP_add_right, polyP_smul_left, polyP_smul_right,
      hPc_left, hPc_right, hP00, hP02, hP20, hP22, smul_zero, add_zero]
  · intro hP
    have h4ne0 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by ring]
      exact mul_ne_zero h2 h2
    have hQ : ∀ y : A, polyQ B c y = 0 := fun y ↦ by
      have hPy := polyP_self_left hB hc hcc y
      rw [hP c y] at hPy
      exact (smul_eq_zero.mp hPy.symm).resolve_left h4ne0
    obtain ⟨hspan, -⟩ := (forall_polyQ_eq_zero_iff hB hc hc0).mp hQ
    refine isJordanHalfAxis_iff_decomp_and_fusion.mpr ⟨hc, hspan, hcc,
      fun x₀ hx₀ y₀ hy₀ ↦ ?_, fun x₀ hx₀ x₂ hx₂ ↦ ?_, fun x₂ hx₂ y₂ hy₂ ↦ ?_⟩
    · rw [mem_eigenspace_iff, zero_smul, ← polyP_zero_zero_eq hB hc hx₀ hy₀, hP x₀ y₀]
    · rw [mem_eigenspace_iff, ← sub_eq_zero, ← polyP_zero_half_eq hB hc hx₀ hx₂, hP x₀ x₂]
    · have hcxy : c * (x₂ * y₂) = B c (x₂ * y₂) • c :=
        sub_eq_zero.mp (polyP_half_half_eq hB hc hx₂ hy₂ ▸ hP x₂ y₂)
      have hz₀ : x₂ * y₂ - B c (x₂ * y₂) • c ∈ eigenspace K c 0 := by
        rw [mem_eigenspace_iff, zero_smul, mul_sub, hcxy, mul_smul_comm, hc.eq, sub_self]
      have hdecomp : x₂ * y₂ = B c (x₂ * y₂) • c + (x₂ * y₂ - B c (x₂ * y₂) • c) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨B c (x₂ * y₂), rfl⟩) hz₀

end LemmaQPParts23

/-! ### 6. Linearity and idempotence of Peirce projections and Miyamoto action -/

section JordanPartsGeneral

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [SMulCommClass K A A] {η : K}

/-- For $x_0 \in A_0(a)$, its $0$-component along `a` is $x_0$ itself. -/
theorem jordanZeroPart_eq_self_of_mem_zero {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha x₀ = x₀ := by
  have heq : axisProj ha x₀ • a + jordanZeroPart ha x₀ + jordanEtaPart ha x₀ =
      (0 : K) • a + x₀ + 0 := by
    rw [← eq_axisProj_add_jordanParts ha x₀, zero_smul, zero_add, add_zero]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha x₀) hx₀
    (jordanEtaPart_mem ha x₀) (Submodule.zero_mem _) heq).2.1

/-- For $x_0 \in A_0(a)$, its $\eta$-component along `a` vanishes. -/
theorem jordanEtaPart_eq_zero_of_mem_zero {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha x₀ = 0 := by
  have heq : axisProj ha x₀ • a + jordanZeroPart ha x₀ + jordanEtaPart ha x₀ =
      (0 : K) • a + x₀ + 0 := by
    rw [← eq_axisProj_add_jordanParts ha x₀, zero_smul, zero_add, add_zero]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha x₀) hx₀
    (jordanEtaPart_mem ha x₀) (Submodule.zero_mem _) heq).2.2

private lemma jordanEtaPart_eq_self_of_mem_eta {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {xη : A} (hxη : xη ∈ eigenspace K a η) :
    jordanEtaPart ha xη = xη := by
  have heq : axisProj ha xη • a + jordanZeroPart ha xη + jordanEtaPart ha xη =
      (0 : K) • a + 0 + xη := by
    rw [← eq_axisProj_add_jordanParts ha xη, zero_smul, add_zero, zero_add]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha xη) (Submodule.zero_mem _)
    (jordanEtaPart_mem ha xη) hxη heq).2.2

private lemma jordanZeroPart_eq_zero_of_mem_eta {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {xη : A} (hxη : xη ∈ eigenspace K a η) :
    jordanZeroPart ha xη = 0 := by
  have heq : axisProj ha xη • a + jordanZeroPart ha xη + jordanEtaPart ha xη =
      (0 : K) • a + 0 + xη := by
    rw [← eq_axisProj_add_jordanParts ha xη, zero_smul, add_zero, zero_add]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha xη) (Submodule.zero_mem _)
    (jordanEtaPart_mem ha xη) hxη heq).2.1

@[scoped simp] theorem jordanZeroPart_zero {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    jordanZeroPart ha 0 = 0 :=
  jordanZeroPart_eq_self_of_mem_zero ha (Submodule.zero_mem _)

@[scoped simp] theorem jordanEtaPart_zero {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    jordanEtaPart ha 0 = 0 :=
  jordanEtaPart_eq_zero_of_mem_zero ha (Submodule.zero_mem _)

private lemma jordanParts_add_aux {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x y : A) :
    jordanZeroPart ha (x + y) = jordanZeroPart ha x + jordanZeroPart ha y ∧
      jordanEtaPart ha (x + y) = jordanEtaPart ha x + jordanEtaPart ha y := by
  have hxy := eq_axisProj_add_jordanParts ha (x + y)
  have hx := eq_axisProj_add_jordanParts ha x
  have hy := eq_axisProj_add_jordanParts ha y
  have heq : axisProj ha (x + y) • a + jordanZeroPart ha (x + y) + jordanEtaPart ha (x + y) =
      (axisProj ha x + axisProj ha y) • a + (jordanZeroPart ha x + jordanZeroPart ha y) +
        (jordanEtaPart ha x + jordanEtaPart ha y) := by
    calc axisProj ha (x + y) • a + jordanZeroPart ha (x + y) + jordanEtaPart ha (x + y)
        = x + y := hxy.symm
      _ = (axisProj ha x • a + jordanZeroPart ha x + jordanEtaPart ha x) +
            (axisProj ha y • a + jordanZeroPart ha y + jordanEtaPart ha y) := by
          rw [← hx, ← hy]
      _ = (axisProj ha x + axisProj ha y) • a + (jordanZeroPart ha x + jordanZeroPart ha y) +
            (jordanEtaPart ha x + jordanEtaPart ha y) := by
          rw [add_smul]; abel
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha (x + y))
    (Submodule.add_mem _ (jordanZeroPart_mem ha x) (jordanZeroPart_mem ha y))
    (jordanEtaPart_mem ha (x + y))
    (Submodule.add_mem _ (jordanEtaPart_mem ha x) (jordanEtaPart_mem ha y)) heq).2

@[scoped simp] theorem jordanZeroPart_add {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x y : A) :
    jordanZeroPart ha (x + y) = jordanZeroPart ha x + jordanZeroPart ha y :=
  (jordanParts_add_aux ha x y).1

@[scoped simp] theorem jordanEtaPart_add {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x y : A) :
    jordanEtaPart ha (x + y) = jordanEtaPart ha x + jordanEtaPart ha y :=
  (jordanParts_add_aux ha x y).2

private lemma jordanParts_smul_aux {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (r : K) (x : A) :
    jordanZeroPart ha (r • x) = r • jordanZeroPart ha x ∧
      jordanEtaPart ha (r • x) = r • jordanEtaPart ha x := by
  have hrx := eq_axisProj_add_jordanParts ha (r • x)
  have hx := eq_axisProj_add_jordanParts ha x
  have heq : axisProj ha (r • x) • a + jordanZeroPart ha (r • x) + jordanEtaPart ha (r • x) =
      (r * axisProj ha x) • a + r • jordanZeroPart ha x + r • jordanEtaPart ha x := by
    rw [← hrx, mul_smul, ← smul_add, ← smul_add, ← hx]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha (r • x))
    (Submodule.smul_mem _ r (jordanZeroPart_mem ha x))
    (jordanEtaPart_mem ha (r • x))
    (Submodule.smul_mem _ r (jordanEtaPart_mem ha x)) heq).2

@[scoped simp] theorem jordanZeroPart_smul {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (r : K) (x : A) :
    jordanZeroPart ha (r • x) = r • jordanZeroPart ha x :=
  (jordanParts_smul_aux ha r x).1

@[scoped simp] theorem jordanEtaPart_smul {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (r : K) (x : A) :
    jordanEtaPart ha (r • x) = r • jordanEtaPart ha x :=
  (jordanParts_smul_aux ha r x).2

@[scoped simp] theorem jordanZeroPart_neg {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha (-x) = -jordanZeroPart ha x := by
  rw [← neg_one_smul K x, jordanZeroPart_smul, neg_one_smul]

@[scoped simp] theorem jordanEtaPart_neg {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha (-x) = -jordanEtaPart ha x := by
  rw [← neg_one_smul K x, jordanEtaPart_smul, neg_one_smul]

@[scoped simp] theorem jordanZeroPart_sub {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x y : A) :
    jordanZeroPart ha (x - y) = jordanZeroPart ha x - jordanZeroPart ha y := by
  rw [sub_eq_add_neg, jordanZeroPart_add, jordanZeroPart_neg, sub_eq_add_neg]

@[scoped simp] theorem jordanEtaPart_sub {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x y : A) :
    jordanEtaPart ha (x - y) = jordanEtaPart ha x - jordanEtaPart ha y := by
  rw [sub_eq_add_neg, jordanEtaPart_add, jordanEtaPart_neg, sub_eq_add_neg]

@[scoped simp] theorem jordanZeroPart_self {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    jordanZeroPart ha a = 0 := by
  have heq : axisProj ha a • a + jordanZeroPart ha a + jordanEtaPart ha a =
      (1 : K) • a + 0 + 0 := by
    rw [← eq_axisProj_add_jordanParts ha a, one_smul, add_zero, add_zero]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha a) (Submodule.zero_mem _)
    (jordanEtaPart_mem ha a) (Submodule.zero_mem _) heq).2.1

@[scoped simp] theorem jordanEtaPart_self {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    jordanEtaPart ha a = 0 := by
  have heq : axisProj ha a • a + jordanZeroPart ha a + jordanEtaPart ha a =
      (1 : K) • a + 0 + 0 := by
    rw [← eq_axisProj_add_jordanParts ha a, one_smul, add_zero, add_zero]
  exact (jordan_decomp_unique ha (jordanZeroPart_mem ha a) (Submodule.zero_mem _)
    (jordanEtaPart_mem ha a) (Submodule.zero_mem _) heq).2.2

@[scoped simp] theorem jordanZeroPart_jordanZeroPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha (jordanZeroPart ha x) = jordanZeroPart ha x :=
  jordanZeroPart_eq_self_of_mem_zero ha (jordanZeroPart_mem ha x)

@[scoped simp] theorem jordanEtaPart_jordanEtaPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha (jordanEtaPart ha x) = jordanEtaPart ha x :=
  jordanEtaPart_eq_self_of_mem_eta ha (jordanEtaPart_mem ha x)

@[scoped simp] theorem jordanZeroPart_jordanEtaPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha (jordanEtaPart ha x) = 0 :=
  jordanZeroPart_eq_zero_of_mem_eta ha (jordanEtaPart_mem ha x)

@[scoped simp] theorem jordanEtaPart_jordanZeroPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha (jordanZeroPart ha x) = 0 :=
  jordanEtaPart_eq_zero_of_mem_zero ha (jordanZeroPart_mem ha x)

@[scoped simp] theorem axis_mul_jordanZeroPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    a * jordanZeroPart ha x = 0 :=
  axis_mul_of_mem_zero (jordanZeroPart_mem ha x)

@[scoped simp] theorem jordanZeroPart_mul_axis {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha x * a = 0 :=
  mul_axis_of_mem_zero (jordanZeroPart_mem ha x)

@[scoped simp] theorem axis_mul_jordanEtaPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    a * jordanEtaPart ha x = η • jordanEtaPart ha x :=
  (mem_eigenspace_iff K).mp (jordanEtaPart_mem ha x)

@[scoped simp] theorem jordanEtaPart_mul_axis {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha x * a = η • jordanEtaPart ha x :=
  mul_comm (jordanEtaPart ha x) a ▸ axis_mul_jordanEtaPart ha x

@[scoped simp] theorem miyamoto_axis {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    miyamoto ha a = a :=
  miyamoto_self ha (by simp)

/-- The Miyamoto involution $\tau_a$ fixes every element of $A_0(a)$. -/
theorem miyamoto_of_mem_zero {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    miyamoto ha x₀ = x₀ :=
  miyamoto_apply_of_mem_posSubspace ha
    ((posSubspace_def (jordanFusionLaw η hη0 hη1) a).symm ▸
      mem_eigenspaceSum_of_mem K (by simp) hx₀)

private lemma miyamoto_of_mem_eta {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {xη : A} (hxη : xη ∈ eigenspace K a η) :
    miyamoto ha xη = -xη :=
  miyamoto_apply_of_mem_negSubspace ha
    ((negSubspace_def (jordanFusionLaw η hη0 hη1) a).symm ▸
      mem_eigenspaceSum_of_mem K (by simp) hxη)

@[scoped simp] theorem miyamoto_jordanZeroPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    miyamoto ha (jordanZeroPart ha x) = jordanZeroPart ha x :=
  miyamoto_of_mem_zero ha (jordanZeroPart_mem ha x)

@[scoped simp] theorem miyamoto_jordanEtaPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    miyamoto ha (jordanEtaPart ha x) = -jordanEtaPart ha x :=
  miyamoto_of_mem_eta ha (jordanEtaPart_mem ha x)

@[scoped simp] theorem jordanZeroPart_miyamoto {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha (miyamoto ha x) = jordanZeroPart ha x := by
  nth_rw 1 [eq_axisProj_add_jordanParts ha x]
  simp

@[scoped simp] theorem jordanEtaPart_miyamoto {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha (miyamoto ha x) = -jordanEtaPart ha x := by
  nth_rw 1 [eq_axisProj_add_jordanParts ha x]
  simp

@[scoped simp] theorem jordanZeroPart_axis_mul {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha (a * x) = 0 := by
  nth_rw 1 [eq_axisProj_add_jordanParts ha x]
  rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, axis_mul_jordanZeroPart,
    axis_mul_jordanEtaPart, add_zero, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_smul, jordanZeroPart_self, jordanZeroPart_jordanEtaPart,
    smul_zero, smul_zero, add_zero]

@[scoped simp] theorem jordanZeroPart_mul_axis' {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha (x * a) = 0 :=
  mul_comm x a ▸ jordanZeroPart_axis_mul ha x

@[scoped simp] theorem jordanEtaPart_axis_mul {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha (a * x) = η • jordanEtaPart ha x := by
  nth_rw 1 [eq_axisProj_add_jordanParts ha x]
  rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, axis_mul_jordanZeroPart,
    axis_mul_jordanEtaPart, add_zero, jordanEtaPart_add, jordanEtaPart_smul,
    jordanEtaPart_smul, jordanEtaPart_self, jordanEtaPart_jordanEtaPart,
    smul_zero, zero_add]

@[scoped simp] theorem jordanEtaPart_mul_axis' {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha (x * a) = η • jordanEtaPart ha x :=
  mul_comm x a ▸ jordanEtaPart_axis_mul ha x

end JordanPartsGeneral

/-! ### 7. Explicit formulas for $x_0$ and $x_{1/2}$ and Jordan type $1/2$ calculus API -/

section CalculusAPI

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- For $x_{1/2} \in A_{1/2}(a)$, its $1/2$-component along `a` is $x_{1/2}$ itself. -/
theorem jordanEtaPart_eq_self_of_mem_half {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis x₂ = x₂ :=
  jordanEtaPart_eq_self_of_mem_eta ha.isPrimitiveAxis hx₂

/-- For $x_{1/2} \in A_{1/2}(a)$, its $0$-component along `a` vanishes. -/
theorem jordanZeroPart_eq_zero_of_mem_half {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis x₂ = 0 :=
  jordanZeroPart_eq_zero_of_mem_eta ha.isPrimitiveAxis hx₂

/-- The Miyamoto involution $\tau_a$ negates every element of $A_{1/2}(a)$. -/
theorem miyamoto_of_mem_half {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    miyamoto ha.isPrimitiveAxis x₂ = -x₂ :=
  miyamoto_of_mem_eta ha.isPrimitiveAxis hx₂

/-- Every primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B` satisfies
$Q_a(x) = 0$ for all $x \in A$. -/
theorem IsJordanHalfAxis.polyQ_eq_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    polyQ B a x = 0 :=
  (forall_polyQ_eq_zero_iff hB ha.isIdempotentElem ha.ne_zero).mpr
    ⟨(isJordanHalfAxis_iff_decomp_and_fusion.mp ha).2.1, ha.frobenius_self⟩ x

/-- Every primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B` satisfies
$P_a(x, y) = 0$ for all $x, y \in A$. -/
theorem IsJordanHalfAxis.polyP_eq_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    polyP B a x y = 0 :=
  (isJordanHalfAxis_iff_forall_polyP_eq_zero hB ha.isIdempotentElem ha.frobenius_self).mp ha x y

/-- The Miyamoto involution $\tau_a$ of a primitive axis `a` of Jordan type $1/2$ preserves the
class of primitive axes of Jordan type $1/2$ under any Frobenius form `B`. -/
theorem IsJordanHalfAxis.miyamoto {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) :
    IsJordanHalfAxis B (AxialAlgebra.miyamoto ha.isPrimitiveAxis b) :=
  ⟨ha.isPrimitiveAxis.miyamoto hb.isPrimitiveAxis,
    (frobenius_miyamoto hB ha.isPrimitiveAxis b b).trans hb.frobenius_self⟩

/-- Product formula $a x = B(a, x) a + 2^{-1} x_{1/2}$ along a primitive axis `a` of Jordan type
$1/2$ under a Frobenius form `B`. -/
theorem axis_mul_eq {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a : A}
    (ha : IsJordanHalfAxis B a) (x : A) :
    a * x = B a x • a + (2⁻¹ : K) • jordanEtaPart ha.isPrimitiveAxis x := by
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha x]
  rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, axis_mul_jordanZeroPart,
    axis_mul_jordanEtaPart, add_zero]

/-- Symmetric product formula $x a = B(a, x) a + 2^{-1} x_{1/2}$ along a primitive axis `a` of
Jordan type $1/2$ under a Frobenius form `B`. -/
theorem mul_axis_eq {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a : A}
    (ha : IsJordanHalfAxis B a) (x : A) :
    x * a = B a x • a + (2⁻¹ : K) • jordanEtaPart ha.isPrimitiveAxis x :=
  mul_comm x a ▸ axis_mul_eq hB ha x

/-- Explicit formula $x_0 = x - 2 a x + B(a, x) a$ for the $0$-eigenspace component along a
primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B`. -/
theorem jordanZeroPart_eq {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    jordanZeroPart ha.isPrimitiveAxis x = x - (2 : K) • (a * x) + B a x • a := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hax := axis_mul_eq hB ha x
  have hx := eq_frobenius_add_jordanParts hB ha x
  calc jordanZeroPart ha.isPrimitiveAxis x
      = (B a x • a + jordanZeroPart ha.isPrimitiveAxis x + jordanEtaPart ha.isPrimitiveAxis x) -
          (2 : K) • (B a x • a + (2⁻¹ : K) • jordanEtaPart ha.isPrimitiveAxis x) +
          B a x • a := by
        simp only [smul_add, smul_smul, mul_inv_cancel₀ h2, one_smul]
        module
    _ = x - (2 : K) • (a * x) + B a x • a := by rw [← hx, ← hax]

/-- Explicit formula $x_{1/2} = 2 a x - 2 B(a, x) a$ for the $1/2$-eigenspace component along a
primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B`. -/
theorem jordanEtaPart_eq {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    jordanEtaPart ha.isPrimitiveAxis x = (2 : K) • (a * x) - (2 : K) • (B a x • a) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [axis_mul_eq hB ha x]
  simp only [smul_add, smul_smul, mul_inv_cancel₀ h2, one_smul]
  abel

/-- Uniqueness of the Frobenius three-part decomposition $x = r a + x_0 + x_{1/2}$ along a
primitive axis `a` of Jordan type $1/2$. -/
theorem jordan_decomp_unique_frobenius {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x x₀ x₂ : A} {r : K} (hx₀ : x₀ ∈ eigenspace K a 0) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hx : x = r • a + x₀ + x₂) :
    r = B a x ∧ x₀ = jordanZeroPart ha.isPrimitiveAxis x ∧
      x₂ = jordanEtaPart ha.isPrimitiveAxis x :=
  jordan_decomp_unique ha.isPrimitiveAxis hx₀ (jordanZeroPart_mem ha.isPrimitiveAxis x)
    hx₂ (jordanEtaPart_mem ha.isPrimitiveAxis x)
    (hx.symm.trans (eq_frobenius_add_jordanParts hB ha x))

/-- An element `x : A` vanishes if and only if its Frobenius projection $B(a, x)$ and both Peirce
components $x_0$ and $x_{1/2}$ vanish. -/
theorem parts_eq_zero_iff {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) {x : A} :
    x = 0 ↔ B a x = 0 ∧ jordanZeroPart ha.isPrimitiveAxis x = 0 ∧
      jordanEtaPart ha.isPrimitiveAxis x = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hBax, hx0, hx2⟩
    rw [eq_frobenius_add_jordanParts hB ha x, hBax, hx0, hx2, zero_smul, add_zero, add_zero]

/-- Two elements `x, y : A` are equal if and only if their Frobenius projections and both Peirce
components along `a` coincide. -/
theorem eq_iff_parts_eq {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) {x y : A} :
    x = y ↔ B a x = B a y ∧
      jordanZeroPart ha.isPrimitiveAxis x = jordanZeroPart ha.isPrimitiveAxis y ∧
      jordanEtaPart ha.isPrimitiveAxis x = jordanEtaPart ha.isPrimitiveAxis y := by
  rw [← sub_eq_zero, parts_eq_zero_iff hB ha, map_sub, jordanZeroPart_sub, jordanEtaPart_sub,
    sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-! #### Frobenius orthogonality and decomposition helpers -/

/-- Orthogonality $B(a, x_0) = 0$ between a Jordan type $1/2$ axis `a` and any $x_0 \in A_0(a)$. -/
theorem frobenius_axis_of_mem_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) : B a x₀ = 0 :=
  frobenius_orthogonal_eigenspace hB one_ne_zero ha.isPrimitiveAxis.self_mem_eigenspace_one hx₀

/-- Orthogonality $B(x_0, a) = 0$ between any $x_0 \in A_0(a)$ and a Jordan type $1/2$ axis `a`. -/
theorem frobenius_of_mem_zero_axis {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) : B x₀ a = 0 :=
  (frobenius_symm hB x₀ a).trans (frobenius_axis_of_mem_zero hB ha hx₀)

/-- Orthogonality $B(a, x_{1/2}) = 0$ between a Jordan type $1/2$ axis `a` and any
$x_{1/2} \in A_{1/2}(a)$. -/
theorem frobenius_axis_of_mem_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) : B a x₂ = 0 :=
  frobenius_orthogonal_eigenspace hB two_inv_ne_one.symm
    ha.isPrimitiveAxis.self_mem_eigenspace_one hx₂

/-- Orthogonality $B(x_{1/2}, a) = 0$ between any $x_{1/2} \in A_{1/2}(a)$ and a Jordan type $1/2$
axis `a`. -/
theorem frobenius_of_mem_half_axis {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) : B x₂ a = 0 :=
  (frobenius_symm hB x₂ a).trans (frobenius_axis_of_mem_half hB ha hx₂)

/-- Orthogonality $B(a, x_0) = 0$ of a Jordan type $1/2$ axis `a` with any $0$-component. -/
theorem frobenius_axis_jordanZeroPart {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    B a (jordanZeroPart ha.isPrimitiveAxis x) = 0 :=
  frobenius_axis_of_mem_zero hB ha (jordanZeroPart_mem ha.isPrimitiveAxis x)

/-- Orthogonality $B(x_0, a) = 0$ of any $0$-component with a Jordan type $1/2$ axis `a`. -/
theorem frobenius_jordanZeroPart_axis {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    B (jordanZeroPart ha.isPrimitiveAxis x) a = 0 :=
  frobenius_of_mem_zero_axis hB ha (jordanZeroPart_mem ha.isPrimitiveAxis x)

/-- Orthogonality $B(a, x_{1/2}) = 0$ of a Jordan type $1/2$ axis `a` with any $1/2$-component. -/
theorem frobenius_axis_jordanEtaPart {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    B a (jordanEtaPart ha.isPrimitiveAxis x) = 0 :=
  frobenius_axis_of_mem_half hB ha (jordanEtaPart_mem ha.isPrimitiveAxis x)

/-- Orthogonality $B(x_{1/2}, a) = 0$ of any $1/2$-component with a Jordan type $1/2$ axis `a`. -/
theorem frobenius_jordanEtaPart_axis {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    B (jordanEtaPart ha.isPrimitiveAxis x) a = 0 :=
  frobenius_of_mem_half_axis hB ha (jordanEtaPart_mem ha.isPrimitiveAxis x)

/-- Frobenius invariance $B(a, \tau_a(x)) = B(a, x)$ along the axis `a`. -/
theorem frobenius_axis_miyamoto {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    B a (miyamoto ha.isPrimitiveAxis x) = B a x := by
  nth_rw 1 [← miyamoto_axis ha.isPrimitiveAxis]
  exact frobenius_miyamoto hB ha.isPrimitiveAxis a x

/-- Orthogonality $B(x_0, x_{1/2}) = 0$ between $A_0(a)$ and $A_{1/2}(a)$ under any Frobenius
form `B`. -/
theorem frobenius_zero_half_eq_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a x₀ x₂ : A}
    (hx₀ : x₀ ∈ eigenspace K a 0) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) : B x₀ x₂ = 0 :=
  frobenius_orthogonal_eigenspace hB two_inv_ne_zero.symm hx₀ hx₂

/-- Orthogonality $B(x_{1/2}, x_0) = 0$ between $A_{1/2}(a)$ and $A_0(a)$ under any Frobenius
form `B`. -/
theorem frobenius_half_zero_eq_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a x₂ x₀ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hx₀ : x₀ ∈ eigenspace K a 0) : B x₂ x₀ = 0 :=
  frobenius_orthogonal_eigenspace hB two_inv_ne_zero hx₂ hx₀

/-- Pairing any element `y : A` against $x_0 \in A_0(a)$ depends only on the $0$-component $y_0$:
$B(y, x_0) = B(y_0, x_0)$. -/
theorem frobenius_eq_zeroPart_of_mem_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (y : A)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    B y x₀ = B (jordanZeroPart ha.isPrimitiveAxis y) x₀ := by
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha y]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    frobenius_axis_of_mem_zero hB ha hx₀,
    frobenius_half_zero_eq_zero hB (jordanEtaPart_mem ha.isPrimitiveAxis y) hx₀,
    mul_zero, zero_add, add_zero]

/-- Symmetric pairing formula $B(x_0, y) = B(x_0, y_0)$ for $x_0 \in A_0(a)$. -/
theorem frobenius_eq_zeroPart_left_of_mem_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) (y : A) :
    B x₀ y = B x₀ (jordanZeroPart ha.isPrimitiveAxis y) := by
  rw [frobenius_symm hB x₀ y, frobenius_eq_zeroPart_of_mem_zero hB ha y hx₀, frobenius_symm hB]

/-- Pairing any element `y : A` against $x_{1/2} \in A_{1/2}(a)$ depends only on the
$1/2$-component $y_{1/2}$: $B(y, x_{1/2}) = B(y_{1/2}, x_{1/2})$. -/
theorem frobenius_eq_etaPart_of_mem_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (y : A)
    {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B y x₂ = B (jordanEtaPart ha.isPrimitiveAxis y) x₂ := by
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha y]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    frobenius_axis_of_mem_half hB ha hx₂,
    frobenius_zero_half_eq_zero hB (jordanZeroPart_mem ha.isPrimitiveAxis y) hx₂,
    mul_zero, add_zero, zero_add]

/-- Symmetric pairing formula $B(x_{1/2}, y) = B(x_{1/2}, y_{1/2})$ for $x_{1/2} \in A_{1/2}(a)$. -/
theorem frobenius_eq_etaPart_left_of_mem_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (y : A) :
    B x₂ y = B x₂ (jordanEtaPart ha.isPrimitiveAxis y) := by
  rw [frobenius_symm hB x₂ y, frobenius_eq_etaPart_of_mem_half hB ha y hx₂, frobenius_symm hB]

/-- Orthogonal block decomposition
$B(x, y) = B(a, x) B(a, y) + B(x_0, y_0) + B(x_{1/2}, y_{1/2})$ of a Frobenius form `B` along a
primitive axis `a` of Jordan type $1/2$. -/
theorem frobenius_decomp {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    B x y = B a x * B a y +
      B (jordanZeroPart ha.isPrimitiveAxis x) (jordanZeroPart ha.isPrimitiveAxis y) +
      B (jordanEtaPart ha.isPrimitiveAxis x) (jordanEtaPart ha.isPrimitiveAxis y) := by
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha x]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    frobenius_eq_zeroPart_left_of_mem_zero hB ha (jordanZeroPart_mem ha.isPrimitiveAxis x) y,
    frobenius_eq_etaPart_left_of_mem_half hB ha (jordanEtaPart_mem ha.isPrimitiveAxis x) y]

/-! #### Fusion rules for products of eigenspaces -/

/-- Fusion rule $A_0(a) A_0(a) \subseteq A_0(a)$ for a primitive axis `a` of Jordan type $1/2$. -/
theorem zero_mul_zero_mem {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₀ y₀ : A}
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    x₀ * y₀ ∈ eigenspace K a 0 :=
  (isJordanHalfAxis_iff_decomp_and_fusion.mp ha).2.2.2.1 x₀ hx₀ y₀ hy₀

/-- Fusion rule $A_0(a) A_{1/2}(a) \subseteq A_{1/2}(a)$ for a primitive axis `a` of Jordan type
$1/2$. -/
theorem zero_mul_half_mem {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₀ x₂ : A}
    (hx₀ : x₀ ∈ eigenspace K a 0) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    x₀ * x₂ ∈ eigenspace K a 2⁻¹ :=
  (isJordanHalfAxis_iff_decomp_and_fusion.mp ha).2.2.2.2.1 x₀ hx₀ x₂ hx₂

/-- Fusion rule $A_{1/2}(a) A_0(a) \subseteq A_{1/2}(a)$ for a primitive axis `a` of Jordan type
$1/2$. -/
theorem half_mul_zero_mem {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ x₀ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hx₀ : x₀ ∈ eigenspace K a 0) :
    x₂ * x₀ ∈ eigenspace K a 2⁻¹ :=
  mul_comm x₂ x₀ ▸ zero_mul_half_mem ha hx₀ hx₂

/-- Fusion rule $A_{1/2}(a) A_{1/2}(a) \subseteq K a \sqcup A_0(a)$ for a primitive axis `a` of
Jordan type $1/2$. -/
theorem half_mul_half_mem {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ y₂ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    x₂ * y₂ ∈ (K ∙ a) ⊔ eigenspace K a 0 :=
  (isJordanHalfAxis_iff_decomp_and_fusion.mp ha).2.2.2.2.2 x₂ hx₂ y₂ hy₂

/-- Vanishing $(x_{1/2} y_{1/2})_{1/2} = 0$ of the $1/2$-component of the product of two elements
in $A_{1/2}(a)$. -/
theorem jordanEtaPart_half_mul_half {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ y₂ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis (x₂ * y₂) = 0 := by
  obtain ⟨u, hu, v₀, hv₀, hxy⟩ := Submodule.mem_sup.mp (half_mul_half_mem ha hx₂ hy₂)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [← hxy, jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_self,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hv₀, smul_zero, add_zero]

@[scoped simp] theorem jordanEtaPart_jordanEtaPart_mul_jordanEtaPart {a : A}
    (ha :
      IsPrimitiveAxis (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).toFusionLaw a)
    (x y : A) :
    jordanEtaPart ha (jordanEtaPart ha x * jordanEtaPart ha y) = 0 := by
  have hm := ha.mul_mem_eigenspaceSum (by simp) (by simp)
    (jordanEtaPart_mem ha x) (jordanEtaPart_mem ha y)
  rw [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert, eigenspaceSum_singleton,
    ha.eigenspace_one] at hm
  obtain ⟨u, hu, v₀, hv₀, hxy⟩ := Submodule.mem_sup.mp hm
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [← hxy, jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_self,
    jordanEtaPart_eq_zero_of_mem_zero ha hv₀, smul_zero, add_zero]

/-- Decomposition $x_{1/2} y_{1/2} = B(a, x_{1/2} y_{1/2}) a + (x_{1/2} y_{1/2})_0$ for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$ along a primitive axis `a` of Jordan type $1/2$. -/
theorem half_mul_half_eq {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) {x₂ y₂ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    x₂ * y₂ = B a (x₂ * y₂) • a + jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) := by
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha (x₂ * y₂)]
  rw [jordanEtaPart_half_mul_half ha hx₂ hy₂, add_zero]

/-- Decomposition $x_{1/2} y_{1/2} = (2^{-1} B(x_{1/2}, y_{1/2})) a + (x_{1/2} y_{1/2})_0$ for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$ along a primitive axis `a` of Jordan type $1/2$. -/
theorem half_mul_half_eq' {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) {x₂ y₂ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    x₂ * y₂ = (2⁻¹ * B x₂ y₂) • a + jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) := by
  rw [← frobenius_axis_half_mul_half hB hx₂]
  exact half_mul_half_eq hB ha hx₂ hy₂

/-- Formula $(x_{1/2} y_{1/2})_0 = x_{1/2} y_{1/2} - B(a, x_{1/2} y_{1/2}) a$ for the $0$-component
of a product of two $A_{1/2}(a)$ elements. -/
theorem jordanZeroPart_half_mul_half_eq_sub {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) {x₂ y₂ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) = x₂ * y₂ - B a (x₂ * y₂) • a := by
  linear_combination (norm := abel) -(half_mul_half_eq hB ha hx₂ hy₂)

/-- Axis multiplication rule $a (x_{1/2} y_{1/2}) = B(a, x_{1/2} y_{1/2}) a$ for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem axis_mul_half_mul_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) {x₂ y₂ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    a * (x₂ * y₂) = B a (x₂ * y₂) • a := by
  rw [axis_mul_eq hB ha (x₂ * y₂), jordanEtaPart_half_mul_half ha hx₂ hy₂, smul_zero, add_zero]

/-- Annihilation of the axis component when multiplying $x_{1/2} y_{1/2}$ by $z_0 \in A_0(a)$:
$(x_{1/2} y_{1/2}) z_0 = (x_{1/2} y_{1/2})_0 z_0$. -/
theorem half_mul_half_mul_zero {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₂ y₂ z₀ : A}
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹)
    (hz₀ : z₀ ∈ eigenspace K a 0) :
    (x₂ * y₂) * z₀ = jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) * z₀ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hxy := eq_axisProj_add_jordanParts ha.isPrimitiveAxis (x₂ * y₂)
  rw [jordanEtaPart_half_mul_half ha hx₂ hy₂, add_zero] at hxy
  nth_rw 1 [hxy]
  rw [add_mul, smul_mul_assoc, axis_mul_of_mem_zero hz₀, smul_zero, zero_add]

/-- Left-handed companion $z_0 (x_{1/2} y_{1/2}) = z_0 (x_{1/2} y_{1/2})_0$ for $z_0 \in A_0(a)$. -/
theorem zero_mul_half_mul_half {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {z₀ x₂ y₂ : A}
    (hz₀ : z₀ ∈ eigenspace K a 0) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    z₀ * (x₂ * y₂) = z₀ * jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) := by
  rw [mul_comm z₀, half_mul_half_mul_zero ha hx₂ hy₂ hz₀, mul_comm]

end CalculusAPI

end Papers.arxiv_2506_11303
