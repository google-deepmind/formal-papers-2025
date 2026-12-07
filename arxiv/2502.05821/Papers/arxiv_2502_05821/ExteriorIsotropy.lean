module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearMap.Multilinear
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior-Square Subspaces and Isotropic 3-Subspace Bounds

This module formalizes the exterior-square subspace $H \wedge H \le \bigwedge^2 V$, its bridge to
alternating bilinear maps and totally isotropic subspaces, and the dimension lower bound for sums
of exterior squares of distinct $3$-dimensional subspaces over an arbitrary field `K` (including
characteristic $2$).

## Main declarations

- **Exterior-square subspaces**:
  - `wedgeSq`, `wedgeSq_def`, `wedgeSq_eq_span_ιMulti`, `ιMulti_mem_wedgeSq`, `wedgeSq_mono`,
    `wedgeSq_le_iSup`, `iSup_wedgeSq_le`: the canonical image of $\bigwedge^2 U$ inside
    $\bigwedge^2 V$, its span by pure wedge products $x \wedge y$ with $x, y \in U$, and order
    properties.
  - `exteriorPower_map_subtype_injective`, `wedgeSq_inf`, `finrank_wedgeSq`: injectivity of
    inclusion on exterior powers over a field, preservation of intersections, and the dimension
    formula $\dim(U \wedge U) = \binom{\dim U}{2}$.
- **Alternating bilinear bridge**:
  - `bilinSpan`, `bilinSpan_def`, `mem_bilinSpan`, `bilinSpan_le_iff`, `bilinSpan_mono`,
    `bilinSpan_eq_bot_iff`: the subspace spanned by $B(U, U)$.
  - `bilinSpan_eq_map_wedgeSq`, `forall_mem_altBilin_eq_zero_iff`,
    `forall_iSup_mem_altBilin_eq_zero_iff`: identification of $B(U, U)$ with the image of
    $U \wedge U$ under the linear map corresponding to an alternating bilinear map $B$, and
    equivalence between simultaneous total isotropy of subspaces $(H_i)_i$ and vanishing on
    $\sum_i H_i \wedge H_i$.
- **Three-dimensional subspace exterior-square lower bound**:
  - `finrank_iSup_le_finrank_iSup_wedgeSq`: $\dim \sum_{i=1}^k H_i \le \dim \sum_{i=1}^k
    H_i \wedge H_i$ for distinct $3$-dimensional subspaces $H_1, \dots, H_k \le V$.
  - `finrank_iSup_wedgeSq_eq_iff`, `finrank_iSup_wedgeSq_eq_iff_finrank_eq_three_mul`: equality
    holds if and only if $H_1, \dots, H_k$ are independent, i.e., $\dim \sum_{i=1}^k H_i = 3k$.
  - `finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_not_iSupIndep`,
    `finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_finrank_lt`: strict $+1$ gap when
    $H_1, \dots, H_k$ are not independent.

## Source correspondence

- `main.tex` (`arXiv:2502.05821v2`), Section 4:
  - Setup of $H \wedge H \le V \wedge V$, $\dim V \wedge V = \binom{n}{2}$, and alternating map
    correspondence (ll. 466–470): `wedgeSq`, `finrank_wedgeSq`, `bilinSpan_eq_map_wedgeSq`,
    `forall_iSup_mem_altBilin_eq_zero_iff`.
  - `\label{lem:H_i^H_i}` (ll. 474–532): `finrank_iSup_le_finrank_iSup_wedgeSq`,
    `finrank_iSup_wedgeSq_eq_iff`, `finrank_iSup_wedgeSq_eq_iff_finrank_eq_three_mul`.
  - Application in `\label{prop:alt-1}`(2) (l. 623):
    `finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_finrank_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

section WedgeSq

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The exterior square `H ∧ H` of a submodule `U ≤ V`, defined as the range of
`exteriorPower.map 2 U.subtype : ⋀[K]^2 U →ₗ[K] ⋀[K]^2 V`. -/
noncomputable def wedgeSq (U : Submodule K V) : Submodule K (⋀[K]^2 V) :=
  LinearMap.range (exteriorPower.map (R := K) 2 U.subtype)

/-- Definitional characterization of `wedgeSq`. -/
theorem wedgeSq_def (U : Submodule K V) :
    wedgeSq U = LinearMap.range (exteriorPower.map (R := K) 2 U.subtype) :=
  rfl

/-- Pure wedge products `exteriorPower.ιMulti K 2 ![x, y]` with `x, y ∈ U` belong to `wedgeSq U`. -/
theorem ιMulti_mem_wedgeSq {U : Submodule K V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    exteriorPower.ιMulti K 2 ![x, y] ∈ wedgeSq U := by
  refine ⟨exteriorPower.ιMulti K 2 ![⟨x, hx⟩, ⟨y, hy⟩], ?_⟩
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- `wedgeSq U` is spanned over `K` by pure wedge products `exteriorPower.ιMulti K 2 ![x, y]`
with `x, y ∈ U`. -/
theorem wedgeSq_eq_span_ιMulti (U : Submodule K V) :
    wedgeSq U = Submodule.span K {exteriorPower.ιMulti K 2 ![x, y] | (x ∈ U) (y ∈ U)} := by
  rw [wedgeSq_def, LinearMap.range_eq_map, ← exteriorPower.ιMulti_span K 2 U, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨v 0, (v 0).2, v 1, (v 1).2, ?_⟩
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    ext i
    fin_cases i <;> rfl
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨exteriorPower.ιMulti K 2 ![⟨x, hx⟩, ⟨y, hy⟩], ⟨![⟨x, hx⟩, ⟨y, hy⟩], rfl⟩, ?_⟩
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    ext i
    fin_cases i <;> rfl

/-- `wedgeSq` is monotone with respect to submodule inclusion. -/
theorem wedgeSq_mono {U₁ U₂ : Submodule K V} (h : U₁ ≤ U₂) :
    wedgeSq U₁ ≤ wedgeSq U₂ := by
  rw [wedgeSq_eq_span_ιMulti, wedgeSq_eq_span_ιMulti]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, h hy, rfl⟩

/-- The exterior square of each member of a family `H` lies in the exterior square of `⨆ j, H j`. -/
theorem wedgeSq_le_iSup {ι : Sort*} (H : ι → Submodule K V) (i : ι) :
    wedgeSq (H i) ≤ wedgeSq (⨆ j, H j) :=
  wedgeSq_mono (le_iSup H i)

/-- The supremum of `wedgeSq (H i)` is contained in `wedgeSq (⨆ i, H i)`. -/
theorem iSup_wedgeSq_le {ι : Sort*} (H : ι → Submodule K V) :
    (⨆ i, wedgeSq (H i)) ≤ wedgeSq (⨆ i, H i) :=
  iSup_le (wedgeSq_le_iSup H)

end WedgeSq

section BilinSpan

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The `R`-submodule of `W` spanned by all values `B x y` with `x, y ∈ U`. -/
def bilinSpan (B : LinearMap.BilinMap R V W) (U : Submodule R V) : Submodule R W :=
  Submodule.span R {w | ∃ x ∈ U, ∃ y ∈ U, B x y = w}

/-- Definitional characterization of `bilinSpan`. -/
theorem bilinSpan_def (B : LinearMap.BilinMap R V W) (U : Submodule R V) :
    bilinSpan B U = Submodule.span R {w | ∃ x ∈ U, ∃ y ∈ U, B x y = w} :=
  rfl

/-- Every value `B x y` for `x, y ∈ U` belongs to `bilinSpan B U`. -/
theorem mem_bilinSpan (B : LinearMap.BilinMap R V W) {U : Submodule R V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) : B x y ∈ bilinSpan B U :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- `bilinSpan B U ≤ N` holds if and only if `B x y ∈ N` for all `x, y ∈ U`. -/
theorem bilinSpan_le_iff (B : LinearMap.BilinMap R V W) (U : Submodule R V)
    {N : Submodule R W} :
    bilinSpan B U ≤ N ↔ ∀ x ∈ U, ∀ y ∈ U, B x y ∈ N := by
  rw [bilinSpan_def, Submodule.span_le]
  constructor
  · intro h x hx y hy
    exact h ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- `bilinSpan B` is monotone in the submodule `U`. -/
theorem bilinSpan_mono (B : LinearMap.BilinMap R V W) {U₁ U₂ : Submodule R V} (h : U₁ ≤ U₂) :
    bilinSpan B U₁ ≤ bilinSpan B U₂ := by
  rw [bilinSpan_le_iff]
  intro x hx y hy
  exact mem_bilinSpan B (h hx) (h hy)

/-- `bilinSpan B U = ⊥` if and only if `U` is totally isotropic for `B`. -/
theorem bilinSpan_eq_bot_iff (B : LinearMap.BilinMap R V W) (U : Submodule R V) :
    bilinSpan B U = ⊥ ↔ ∀ x ∈ U, ∀ y ∈ U, B x y = 0 := by
  rw [← le_bot_iff, bilinSpan_le_iff]
  simp only [Submodule.mem_bot]

end BilinSpan

section AltBridge

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- For an alternating bilinear map `B`, `bilinSpan B U` is the image of `wedgeSq U` under the
associated linear map `(⋀[K]^2 V) →ₗ[K] W`. -/
theorem bilinSpan_eq_map_wedgeSq (B : LinearMap.BilinMap.altSubmodule K V W)
    (U : Submodule K V) :
    bilinSpan (B : LinearMap.BilinMap K V W) U =
      Submodule.map ((exteriorPower.altBilinSubmoduleEquiv K V W).symm B) (wedgeSq U) := by
  rw [bilinSpan_def, wedgeSq_eq_span_ιMulti, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨exteriorPower.ιMulti K 2 ![x, y], ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [exteriorPower.altBilinSubmoduleEquiv_symm_apply_ιMulti]
    rfl
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rw [exteriorPower.altBilinSubmoduleEquiv_symm_apply_ιMulti]
    rfl

/-- A subspace `U` is totally isotropic for an alternating bilinear map `B` if and only if
`wedgeSq U` is contained in the kernel of the induced linear map on `⋀[K]^2 V`. -/
theorem forall_mem_altBilin_eq_zero_iff (B : LinearMap.BilinMap.altSubmodule K V W)
    (U : Submodule K V) :
    (∀ x ∈ U, ∀ y ∈ U, (B : LinearMap.BilinMap K V W) x y = 0) ↔
      wedgeSq U ≤ LinearMap.ker ((exteriorPower.altBilinSubmoduleEquiv K V W).symm B) := by
  rw [← bilinSpan_eq_bot_iff, bilinSpan_eq_map_wedgeSq, ← le_bot_iff,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot]

/-- Every member of a family `H` of subspaces is totally isotropic for an alternating bilinear map
`B` if and only if `⨆ i, wedgeSq (H i)` lies in the kernel of the induced linear map. -/
theorem forall_iSup_mem_altBilin_eq_zero_iff {ι : Sort*}
    (B : LinearMap.BilinMap.altSubmodule K V W) (H : ι → Submodule K V) :
    (∀ i, ∀ x ∈ H i, ∀ y ∈ H i, (B : LinearMap.BilinMap K V W) x y = 0) ↔
      (⨆ i, wedgeSq (H i)) ≤
        LinearMap.ker ((exteriorPower.altBilinSubmoduleEquiv K V W).symm B) := by
  rw [iSup_le_iff]
  exact forall_congr' fun i ↦ forall_mem_altBilin_eq_zero_iff B (H i)

end AltBridge

section FieldProperties

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field, the inclusion `U.subtype` induces an injective linear map on `⋀[K]^n U`. -/
theorem exteriorPower_map_subtype_injective {n : ℕ} (U : Submodule K V) :
    Function.Injective (exteriorPower.map (R := K) n U.subtype) := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  refine exteriorPower.map_injective (U.projectionOnto W hW) ?_
  ext x
  simp

private lemma isInternal_comap_iSup {ι : Type*} [DecidableEq ι] (H : ι → Submodule K V)
    (hH : iSupIndep H) :
    DirectSum.IsInternal (fun i ↦ (H i).comap (⨆ j, H j).subtype) := by
  let W := ⨆ j, H j
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · let e : Submodule K W ≃o Set.Iic W := W.mapIic
    rw [← iSupIndep_map_orderIso_iff e]
    have hfun : (e ∘ fun i ↦ (H i).comap W.subtype) = fun i ↦ ⟨H i, le_iSup H i⟩ := by
      ext i m
      change m ∈ ((H i).comap W.subtype).map W.subtype ↔ _
      rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup H i)]
    rw [hfun]
    exact iSupIndep.of_coe_Iic_comp hH
  · apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine iSup_congr fun i ↦ ?_
    rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup H i)]

private lemma basis_repr_ιMulti_eq_zero_of_notMem {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {W : Type*} [AddCommGroup W] [Module K W]
    {A : ι → Submodule K W} (hInt : DirectSum.IsInternal A)
    (b : ∀ i, Module.Basis (α i) K (A i))
    [LinearOrder (Σ i, α i)]
    {S : Set ι} {u v : W} (hu : u ∈ ⨆ i ∈ S, A i) (hv : v ∈ ⨆ i ∈ S, A i)
    {s : Set.powersetCard (Σ i, α i) 2} {c : Σ i, α i} (hcs : c ∈ s) (hcS : c.1 ∉ S) :
    ((hInt.collectedBasis b).exteriorPower 2).repr
      (exteriorPower.ιMulti K 2 ![u, v]) s = 0 := by
  let B := hInt.collectedBasis b
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  obtain ⟨q, hq⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s c).mpr hcs
  apply Matrix.det_eq_zero_of_column_eq_zero q
  intro p
  simp only [Matrix.of_apply, hq, Module.Basis.coord_apply]
  have hvanish : ∀ w ∈ ⨆ i ∈ S, A i, B.repr w c = 0 := by
    have hle : (⨆ i ∈ S, A i) ≤ LinearMap.ker (B.coord c) := by
      refine iSup₂_le fun i hi x hx ↦ ?_
      rw [LinearMap.mem_ker, Module.Basis.coord_apply]
      exact hInt.collectedBasis_repr_of_mem_ne b (fun (h : i = c.1) ↦ hcS (h ▸ hi)) hx
    intro w hw
    exact hle hw
  fin_cases p
  · exact hvanish u hu
  · exact hvanish v hv

private lemma basis_repr_mem_wedgeSq_eq_zero {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {W : Type*} [AddCommGroup W] [Module K W]
    {A : ι → Submodule K W} (hInt : DirectSum.IsInternal A)
    (b : ∀ i, Module.Basis (α i) K (A i))
    [LinearOrder (Σ i, α i)]
    {S : Set ι} {z : ⋀[K]^2 W} (hz : z ∈ wedgeSq (⨆ i ∈ S, A i))
    {s : Set.powersetCard (Σ i, α i) 2} {c : Σ i, α i} (hcs : c ∈ s) (hcS : c.1 ∉ S) :
    ((hInt.collectedBasis b).exteriorPower 2).repr z s = 0 := by
  let E := (hInt.collectedBasis b).exteriorPower 2
  have hker : wedgeSq (⨆ i ∈ S, A i) ≤ LinearMap.ker (E.coord s) := by
    rw [wedgeSq_eq_span_ιMulti, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply]
    exact basis_repr_ιMulti_eq_zero_of_notMem hInt b hu hv hcs hcS
  exact LinearMap.mem_ker.mp (hker hz)

/-- Over a field, `wedgeSq` distributes over binary intersections:
`wedgeSq (U₁ ⊓ U₂) = wedgeSq U₁ ⊓ wedgeSq U₂`. -/
theorem wedgeSq_inf (U₁ U₂ : Submodule K V) :
    wedgeSq (U₁ ⊓ U₂) = wedgeSq U₁ ⊓ wedgeSq U₂ := by
  classical
  refine le_antisymm (le_inf (wedgeSq_mono inf_le_left) (wedgeSq_mono inf_le_right)) ?_
  let I := U₁ ⊓ U₂
  obtain ⟨C₁', hC₁'⟩ := (I.comap U₁.subtype).exists_isCompl
  obtain ⟨C₂', hC₂'⟩ := (I.comap U₂.subtype).exists_isCompl
  let C₁ : Submodule K V := C₁'.map U₁.subtype
  let C₂ : Submodule K V := C₂'.map U₂.subtype
  have hI₁ : I ≤ U₁ := inf_le_left
  have hI₂ : I ≤ U₂ := inf_le_right
  have hC₁_le : C₁ ≤ U₁ := Submodule.map_subtype_le U₁ C₁'
  have hC₂_le : C₂ ≤ U₂ := Submodule.map_subtype_le U₂ C₂'
  have hdisj₁ : Disjoint I C₁ := by
    rw [Submodule.disjoint_def]
    intro x hxI hxC₁
    obtain ⟨⟨y, hyU₁⟩, hyC₁', rfl⟩ := Submodule.mem_map.mp hxC₁
    have hyI : (⟨y, hyU₁⟩ : U₁) ∈ I.comap U₁.subtype := hxI
    have h0 := hC₁'.disjoint.le_bot ⟨hyI, hyC₁'⟩
    simp only [Submodule.mem_bot] at h0 ⊢
    exact congrArg Subtype.val h0
  have hdisj₂ : Disjoint I C₂ := by
    rw [Submodule.disjoint_def]
    intro x hxI hxC₂
    obtain ⟨⟨y, hyU₂⟩, hyC₂', rfl⟩ := Submodule.mem_map.mp hxC₂
    have hyI : (⟨y, hyU₂⟩ : U₂) ∈ I.comap U₂.subtype := hxI
    have h0 := hC₂'.disjoint.le_bot ⟨hyI, hyC₂'⟩
    simp only [Submodule.mem_bot] at h0 ⊢
    exact congrArg Subtype.val h0
  have hsup₁ : I ⊔ C₁ = U₁ := by
    apply le_antisymm (sup_le hI₁ hC₁_le)
    intro x hxU₁
    have hmem : (⟨x, hxU₁⟩ : U₁) ∈ I.comap U₁.subtype ⊔ C₁' := by
      rw [hC₁'.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
    have hval : (a : V) + (b : V) = x := congrArg Subtype.val hab
    rw [← hval]
    exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hb)
  have hsup₂ : I ⊔ C₂ = U₂ := by
    apply le_antisymm (sup_le hI₂ hC₂_le)
    intro x hxU₂
    have hmem : (⟨x, hxU₂⟩ : U₂) ∈ I.comap U₂.subtype ⊔ C₂' := by
      rw [hC₂'.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
    have hval : (a : V) + (b : V) = x := congrArg Subtype.val hab
    rw [← hval]
    exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hb)
  let A : Fin 3 → Submodule K V := ![I, C₁, C₂]
  have hIndepA : iSupIndep A := by
    rw [iSupIndep_fin_three]
    refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hvI hvc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Submodule.mem_sup.mp hvc
      have hc₂U₁ : c₂ ∈ U₁ := by
        have hsub : c₁ + c₂ - c₁ = c₂ := add_sub_cancel_left c₁ c₂
        rw [← hsub]
        exact U₁.sub_mem (hI₁ hvI) (hC₁_le hc₁)
      have hc₂I : c₂ ∈ I := ⟨hc₂U₁, hC₂_le hc₂⟩
      have hc₂0 : c₂ = 0 := hdisj₂.le_bot ⟨hc₂I, hc₂⟩
      simp only [hc₂0, add_zero] at hvI ⊢
      exact hdisj₁.le_bot ⟨hvI, hc₁⟩
    · rw [Submodule.disjoint_def]
      intro c₁ hc₁ hvc
      obtain ⟨c₂, hc₂, v, hvI, rfl⟩ := Submodule.mem_sup.mp hvc
      have hc₂U₁ : c₂ ∈ U₁ := by
        have hsub : c₂ + v - v = c₂ := add_sub_cancel_right c₂ v
        rw [← hsub]
        exact U₁.sub_mem (hC₁_le hc₁) (hI₁ hvI)
      have hc₂I : c₂ ∈ I := ⟨hc₂U₁, hC₂_le hc₂⟩
      have hc₂0 : c₂ = 0 := hdisj₂.le_bot ⟨hc₂I, hc₂⟩
      simp only [hc₂0, zero_add] at hc₁ ⊢
      exact hdisj₁.le_bot ⟨hvI, hc₁⟩
    · rw [Submodule.disjoint_def]
      intro c₂ hc₂ hvc
      obtain ⟨v, hvI, c₁, hc₁, rfl⟩ := Submodule.mem_sup.mp hvc
      have hc₂I : v + c₁ ∈ I := ⟨U₁.add_mem (hI₁ hvI) (hC₁_le hc₁), hC₂_le hc₂⟩
      exact hdisj₂.le_bot ⟨hc₂I, hc₂⟩
  let W := ⨆ i, A i
  have hW_eq : W = U₁ ⊔ U₂ := by
    calc W = I ⊔ C₁ ⊔ C₂ := iSup_fin_three
      _ = (I ⊔ C₁) ⊔ (I ⊔ C₂) := by
          rw [← sup_assoc (I ⊔ C₁) I C₂, sup_assoc I C₁ I, sup_comm C₁ I,
            ← sup_assoc I I C₁, sup_idem]
      _ = U₁ ⊔ U₂ := by rw [hsup₁, hsup₂]
  let Asub : Fin 3 → Submodule K W := fun i ↦ (A i).comap W.subtype
  have hInt := isInternal_comap_iSup A hIndepA
  let α := fun i ↦ Module.Free.ChooseBasisIndex K (Asub i)
  let b : ∀ i, Module.Basis (α i) K (Asub i) := fun i ↦ Module.Free.chooseBasis K (Asub i)
  let instLO : LinearOrder (Σ i : Fin 3, α i) := linearOrderOfSTO WellOrderingRel
  let B := hInt.collectedBasis b
  let E := B.exteriorPower 2
  have hU₁_sub : U₁.comap W.subtype = ⨆ i ∈ ({0, 1} : Set (Fin 3)), Asub i := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_comap_subtype, inf_of_le_right (hW_eq ▸ le_sup_left), Submodule.map_iSup]
    have hcongr : (⨆ i, Submodule.map W.subtype (⨆ (_ : i ∈ ({0, 1} : Set (Fin 3))), Asub i)) =
        ⨆ i ∈ ({0, 1} : Set (Fin 3)), A i := by
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_congr fun _ ↦ ?_
      dsimp only [Asub]
      rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup A i)]
    rw [hcongr, iSup_pair]
    exact hsup₁.symm
  have hU₂_sub : U₂.comap W.subtype = ⨆ i ∈ ({0, 2} : Set (Fin 3)), Asub i := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_comap_subtype, inf_of_le_right (hW_eq ▸ le_sup_right), Submodule.map_iSup]
    have hcongr : (⨆ i, Submodule.map W.subtype (⨆ (_ : i ∈ ({0, 2} : Set (Fin 3))), Asub i)) =
        ⨆ i ∈ ({0, 2} : Set (Fin 3)), A i := by
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_congr fun _ ↦ ?_
      dsimp only [Asub]
      rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup A i)]
    rw [hcongr, iSup_pair]
    exact hsup₂.symm
  have hI_sub : I.comap W.subtype = Asub 0 := rfl
  have hmap_wedge : ∀ U : Submodule K V, U ≤ W →
      Submodule.map (exteriorPower.map (R := K) 2 W.subtype) (wedgeSq (U.comap W.subtype)) =
        wedgeSq U := by
    intro U hUW
    rw [wedgeSq_eq_span_ιMulti, Submodule.map_span, wedgeSq_eq_span_ιMulti]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      rw [exteriorPower.map_apply_ιMulti]
      refine ⟨x, hx, y, hy, ?_⟩
      congr 1
      ext j
      fin_cases j <;> rfl
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨exteriorPower.ιMulti K 2 ![⟨x, hUW hx⟩, ⟨y, hUW hy⟩],
        ⟨⟨x, hUW hx⟩, hx, ⟨y, hUW hy⟩, hy, rfl⟩, ?_⟩
      rw [exteriorPower.map_apply_ιMulti]
      congr 1
      ext j
      fin_cases j <;> rfl
  intro z ⟨hz₁, hz₂⟩
  have hzW : z ∈ wedgeSq W := wedgeSq_mono (hW_eq ▸ le_sup_left) hz₁
  obtain ⟨zW, rfl⟩ := hzW
  have hzW₁ : zW ∈ wedgeSq (⨆ i ∈ ({0, 1} : Set (Fin 3)), Asub i) := by
    rw [← hU₁_sub]
    have hm := hmap_wedge U₁ (hW_eq ▸ le_sup_left)
    have hmem : exteriorPower.map (R := K) 2 W.subtype zW ∈
        Submodule.map (exteriorPower.map (R := K) 2 W.subtype) (wedgeSq (U₁.comap W.subtype)) :=
      hm ▸ hz₁
    obtain ⟨z', hz', heq⟩ := Submodule.mem_map.mp hmem
    exact (exteriorPower_map_subtype_injective W heq) ▸ hz'
  have hzW₂ : zW ∈ wedgeSq (⨆ i ∈ ({0, 2} : Set (Fin 3)), Asub i) := by
    rw [← hU₂_sub]
    have hm := hmap_wedge U₂ (hW_eq ▸ le_sup_right)
    have hmem : exteriorPower.map (R := K) 2 W.subtype zW ∈
        Submodule.map (exteriorPower.map (R := K) 2 W.subtype) (wedgeSq (U₂.comap W.subtype)) :=
      hm ▸ hz₂
    obtain ⟨z', hz', heq⟩ := Submodule.mem_map.mp hmem
    exact (exteriorPower_map_subtype_injective W heq) ▸ hz'
  have hzW₀ : zW ∈ wedgeSq (Asub 0) := by
    rw [← E.linearCombination_repr zW, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    refine Submodule.smul_mem _ _ ?_
    have hs0 : ∀ c ∈ s, c.1 = 0 := by
      intro c hcs
      have hne1 : c.1 ≠ 1 := by
        intro hc1
        have hzero := basis_repr_mem_wedgeSq_eq_zero hInt b hzW₂ hcs (by simp [hc1])
        exact Finsupp.mem_support_iff.mp hs hzero
      have hne2 : c.1 ≠ 2 := by
        intro hc2
        have hzero := basis_repr_mem_wedgeSq_eq_zero hInt b hzW₁ hcs (by simp [hc2])
        exact Finsupp.mem_support_iff.mp hs hzero
      rcases c with ⟨i, j⟩
      fin_cases i
      · rfl
      · exact False.elim (hne1 rfl)
      · exact False.elim (hne2 rfl)
    rw [exteriorPower.coe_basis, exteriorPower.ιMulti_family]
    apply ιMulti_mem_wedgeSq
    · exact (hs0 _ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _ |>.mp
        (Set.mem_range_self 0))) ▸ hInt.collectedBasis_mem b _
    · exact (hs0 _ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _ |>.mp
        (Set.mem_range_self 1))) ▸ hInt.collectedBasis_mem b _
  rw [← hI_sub] at hzW₀
  have hm := hmap_wedge I (hW_eq ▸ le_sup_of_le_left hI₁)
  rw [← hm]
  exact Submodule.mem_map_of_mem hzW₀

end FieldProperties

section FiniteDimensionalLemmas

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For any subspace `U ≤ V` of a finite-dimensional vector space,
`dim (U ∧ U) = (dim U).choose 2`. -/
theorem finrank_wedgeSq (U : Submodule K V) :
    Module.finrank K (wedgeSq U) = (Module.finrank K U).choose 2 := by
  rw [wedgeSq_def, LinearMap.finrank_range_of_inj (exteriorPower_map_subtype_injective U),
    exteriorPower.finrank_eq]

private lemma finrank_iSup_le_sum_finrank {ι : Type*} [Fintype ι] (S : ι → Submodule K V) :
    Module.finrank K ↥(⨆ i, S i) ≤ ∑ i, Module.finrank K (S i) := by
  classical
  let f := DirectSum.coeLinearMap S
  have hrange : LinearMap.range f = ⨆ i, S i := DirectSum.range_coeLinearMap
  have hdom : Module.finrank K (DirectSum ι fun i ↦ ↥(S i)) = ∑ i, Module.finrank K (S i) :=
    Module.finrank_directSum K (fun i ↦ ↥(S i))
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, hdom] at hrn
  omega

private lemma finrank_iSup_eq_sum_iff_iSupIndep {ι : Type*} [Fintype ι]
    (S : ι → Submodule K V) :
    Module.finrank K ↥(⨆ i, S i) = ∑ i, Module.finrank K (S i) ↔ iSupIndep S := by
  classical
  let f := DirectSum.coeLinearMap S
  have hrange : LinearMap.range f = ⨆ i, S i := DirectSum.range_coeLinearMap
  have hdom : Module.finrank K (DirectSum ι fun i ↦ ↥(S i)) = ∑ i, Module.finrank K (S i) :=
    Module.finrank_directSum K (fun i ↦ ↥(S i))
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, hdom] at hrn
  rw [iSupIndep_iff_dfinsupp_lsum_injective]
  change _ ↔ Function.Injective f
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- For any family of `k` subspaces of dimension `3`, `dim (∑ i, H i) ≤ 3 * k`. -/
theorem finrank_iSup_le_three_mul {k : ℕ} (H : Fin k → Submodule K V)
    (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, H i) ≤ 3 * k := by
  calc Module.finrank K ↥(⨆ i, H i) ≤ ∑ i, Module.finrank K (H i) :=
        finrank_iSup_le_sum_finrank H
    _ = 3 * k := by simp [hdim, mul_comm]

/-- A family of `k` subspaces of dimension `3` is independent if and only if
`dim (∑ i, H i) = 3 * k`. -/
theorem finrank_iSup_eq_three_mul_iff {k : ℕ} (H : Fin k → Submodule K V)
    (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, H i) = 3 * k ↔ iSupIndep H := by
  have hsum : ∑ i, Module.finrank K (H i) = 3 * k := by simp [hdim, mul_comm]
  rw [← hsum]
  exact finrank_iSup_eq_sum_iff_iSupIndep H

/-- A family of `k` subspaces of dimension `3` fails to be independent if and only if
`dim (∑ i, H i) < 3 * k`. -/
theorem finrank_iSup_lt_three_mul_iff {k : ℕ} (H : Fin k → Submodule K V)
    (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, H i) < 3 * k ↔ ¬ iSupIndep H := by
  rw [← finrank_iSup_eq_three_mul_iff H hdim]
  exact ⟨Nat.ne_of_lt, fun hne ↦ lt_of_le_of_ne (finrank_iSup_le_three_mul H hdim) hne⟩

/-- For any family of `k` subspaces of dimension `3`, `dim (∑ i, H i ∧ H i) ≤ 3 * k`. -/
theorem finrank_iSup_wedgeSq_le_three_mul {k : ℕ} (H : Fin k → Submodule K V)
    (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, wedgeSq (H i)) ≤ 3 * k := by
  calc Module.finrank K ↥(⨆ i, wedgeSq (H i))
      ≤ ∑ i, Module.finrank K (wedgeSq (H i)) :=
        finrank_iSup_le_sum_finrank (fun i ↦ wedgeSq (H i))
    _ = 3 * k := by
        simp [finrank_wedgeSq, hdim, mul_comm]

private lemma iSup_fin_succ_last {α : Type*} [CompleteLattice α] {m : ℕ}
    (f : Fin (m + 1) → α) :
    (⨆ i, f i) = (⨆ i : Fin m, f i.castSucc) ⊔ f (Fin.last m) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ Fin.lastCases le_sup_right (fun j ↦ ?_) i
    exact le_sup_of_le_left (le_iSup (fun j : Fin m ↦ f j.castSucc) j)
  · exact sup_le (iSup_le fun j ↦ le_iSup f j.castSucc) (le_iSup f (Fin.last m))

private lemma ιMulti_pair_ne_zero_of_not_smul {M : Type*} [AddCommGroup M] [Module K M]
    {x y : M} (hx0 : x ≠ 0) (hy : y ∉ K ∙ x) :
    exteriorPower.ιMulti K 2 ![x, y] ≠ 0 := by
  let v : Fin 2 → M := ![x, y]
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • x + g 1 • y = 0 := by
      simpa [v, Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hy
      rw [Submodule.mem_span_singleton]
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      have heq : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg0
      calc (-(g 1)⁻¹ * g 0) • x
          = (g 1)⁻¹ • (-(g 0 • x)) := by rw [neg_mul, neg_smul, mul_smul, ← smul_neg]
        _ = (g 1)⁻¹ • (g 1 • y) := by rw [← heq]
        _ = y := inv_smul_smul₀ h1 y
    have hg0' : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg0
      exact (smul_eq_zero.mp hg0).resolve_right hx0
    intro i
    fin_cases i <;> assumption
  have hli := exteriorPower.ιMulti_family_linearIndependent_field (K := K) 2 hv
  have hne := hli.ne_zero ⟨Finset.univ, Finset.card_fin 2⟩
  have hord : Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, Finset.card_fin 2⟩ : Set.powersetCard (Fin 2) 2) =
      (OrderIso.refl (Fin 2)).toOrderEmbedding := by
    ext i
    have hlt := (Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, Finset.card_fin 2⟩ : Set.powersetCard (Fin 2) 2)).strictMono
      (by decide : (0 : Fin 2) < 1)
    fin_cases i <;> dsimp <;> omega
  simpa [exteriorPower.ιMulti_family, hord, v] using hne

private lemma eq_zero_of_smul_eq_of_ιMulti_ne_zero {M : Type*} [AddCommGroup M] [Module K M]
    {x y : M} {α β : K} (hxy : α • x = β • y) (hne : exteriorPower.ιMulti K 2 ![x, y] ≠ 0) :
    α = 0 ∧ β = 0 := by
  have hα : α = 0 := by
    by_contra hα0
    apply hne
    have hx : x = (α⁻¹ * β) • y := by
      calc x = α⁻¹ • (α • x) := (inv_smul_smul₀ hα0 x).symm
        _ = α⁻¹ • (β • y) := by rw [hxy]
        _ = (α⁻¹ * β) • y := smul_smul α⁻¹ β y
    have hvec : ![x, y] = Function.update ![y, y] 0 ((α⁻¹ * β) • y) := by
      ext i
      fin_cases i <;> simp [hx]
    rw [hvec, AlternatingMap.map_update_smul]
    have h0 : exteriorPower.ιMulti K 2 (Function.update ![y, y] 0 y) = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (by simp) (by decide : (0 : Fin 2) ≠ 1)
    rw [h0, smul_zero]
  have hβ : β = 0 := by
    by_contra hβ0
    apply hne
    have hy : y = (β⁻¹ * α) • x := by
      calc y = β⁻¹ • (β • y) := (inv_smul_smul₀ hβ0 y).symm
        _ = β⁻¹ • (α • x) := by rw [hxy]
        _ = (β⁻¹ * α) • x := smul_smul β⁻¹ α x
    have hvec : ![x, y] = Function.update ![x, x] 1 ((β⁻¹ * α) • x) := by
      ext i
      fin_cases i <;> simp [hy]
    rw [hvec, AlternatingMap.map_update_smul]
    have h0 : exteriorPower.ιMulti K 2 (Function.update ![x, x] 1 x) = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (by simp) (by decide : (0 : Fin 2) ≠ 1)
    rw [h0, smul_zero]
  exact ⟨hα, hβ⟩

private lemma pair_mem_same_summand_of_wedgeSq_le {m : ℕ}
    {H : Fin (m + 1) → Submodule K V}
    (hIndep : iSupIndep (fun i : Fin m ↦ H i.castSucc))
    (hdim : ∀ i, Module.finrank K (H i) = 3)
    (hsub : H (Fin.last m) ≤ ⨆ i : Fin m, H i.castSucc)
    (hwedge : wedgeSq (H (Fin.last m)) ≤ ⨆ i : Fin m, wedgeSq (H i.castSucc))
    {x y : V} (hx : x ∈ H (Fin.last m)) (hy : y ∈ H (Fin.last m))
    (hne : exteriorPower.ιMulti K 2 ![x, y] ≠ 0) :
    ∃ i : Fin m, x ∈ H i.castSucc ∧ y ∈ H i.castSucc := by
  classical
  let H' : Fin m → Submodule K V := fun i ↦ H i.castSucc
  let W := ⨆ i, H' i
  let Asub : Fin m → Submodule K W := fun i ↦ (H' i).comap W.subtype
  have hInt := isInternal_comap_iSup H' hIndep
  let b : ∀ i, Module.Basis (Fin 3) K (Asub i) := fun i ↦ by
    refine Module.finBasisOfFinrankEq K (Asub i) ?_
    rw [(Submodule.comapSubtypeEquivOfLe (le_iSup H' i)).finrank_eq]
    exact hdim i.castSucc
  let instLO : LinearOrder (Σ i : Fin m, Fin 3) := linearOrderOfSTO WellOrderingRel
  let B := hInt.collectedBasis b
  let E := B.exteriorPower 2
  let xW : W := ⟨x, hsub hx⟩
  let yW : W := ⟨y, hsub hy⟩
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Asub) hInt
  let dx := eW.symm xW
  let dy := eW.symm yW
  let xPart : Fin m → W := fun i ↦ (dx i : W)
  let yPart : Fin m → W := fun i ↦ (dy i : W)
  have hxPart_mem : ∀ i, xPart i ∈ Asub i := fun i ↦ (dx i).2
  have hyPart_mem : ∀ i, yPart i ∈ Asub i := fun i ↦ (dy i).2
  have hx_sum : xW = ∑ i, xPart i := by
    have heq : (DirectSum.coeLinearMap Asub) dx = xW := eW.apply_symm_apply xW
    rw [← heq, DirectSum.coeLinearMap_eq_dfinsuppSum,
      DFinsupp.sum_of_support_subset (Finset.subset_univ _) (fun _ _ ↦ rfl)]
  have hy_sum : yW = ∑ i, yPart i := by
    have heq : (DirectSum.coeLinearMap Asub) dy = yW := eW.apply_symm_apply yW
    rw [← heq, DirectSum.coeLinearMap_eq_dfinsuppSum,
      DFinsupp.sum_of_support_subset (Finset.subset_univ _) (fun _ _ ↦ rfl)]
  let xyW := exteriorPower.ιMulti K 2 ![xW, yW]
  have hxyW_ne : xyW ≠ 0 := by
    intro h0
    apply hne
    have hmap := congrArg (exteriorPower.map (R := K) 2 W.subtype) h0
    rw [map_zero, exteriorPower.map_apply_ιMulti] at hmap
    convert hmap using 2
    ext q
    fin_cases q <;> rfl
  have hxyW_mem : xyW ∈ ⨆ i : Fin m, wedgeSq (Asub i) := by
    have hmap_in : exteriorPower.map (R := K) 2 W.subtype xyW ∈
        ⨆ i : Fin m, wedgeSq (H' i) := by
      have heq : exteriorPower.map (R := K) 2 W.subtype xyW =
          exteriorPower.ιMulti K 2 ![x, y] := by
        rw [exteriorPower.map_apply_ιMulti]
        congr 1
        ext q
        fin_cases q <;> rfl
      rw [heq]
      exact hwedge (ιMulti_mem_wedgeSq hx hy)
    have hmap_sub : Submodule.map (exteriorPower.map (R := K) 2 W.subtype)
        (⨆ i : Fin m, wedgeSq (Asub i)) = ⨆ i : Fin m, wedgeSq (H' i) := by
      rw [Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_
      rw [wedgeSq_eq_span_ιMulti, Submodule.map_span, wedgeSq_eq_span_ιMulti]
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
        rw [exteriorPower.map_apply_ιMulti]
        refine ⟨u, hu, v, hv, ?_⟩
        congr 1
        ext q
        fin_cases q <;> rfl
      · rintro ⟨u, hu, v, hv, rfl⟩
        refine ⟨exteriorPower.ιMulti K 2 ![⟨u, le_iSup H' i hu⟩, ⟨v, le_iSup H' i hv⟩],
          ⟨⟨u, le_iSup H' i hu⟩, hu, ⟨v, le_iSup H' i hv⟩, hv, rfl⟩, ?_⟩
        rw [exteriorPower.map_apply_ιMulti]
        congr 1
        ext q
        fin_cases q <;> rfl
    rw [← hmap_sub] at hmap_in
    obtain ⟨z', hz', heq⟩ := Submodule.mem_map.mp hmap_in
    exact (exteriorPower_map_subtype_injective W heq) ▸ hz'
  have hxyW_expand : xyW = ∑ a : Fin m, ∑ b' : Fin m,
      exteriorPower.ιMulti K 2 ![xPart a, yPart b'] := by
    have h1 : exteriorPower.ιMulti K 2 ![∑ a, xPart a, ∑ b', yPart b'] =
        ∑ a, exteriorPower.ιMulti K 2 ![xPart a, ∑ b', yPart b'] := by
      let L : W →ₗ[K] ⋀[K]^2 W :=
        { toFun := fun u ↦ exteriorPower.ιMulti K 2 ![u, ∑ b', yPart b']
          map_add' := fun u₁ u₂ ↦ by
            have heq : ![u₁ + u₂, ∑ b', yPart b'] =
                Function.update ![u₁, ∑ b', yPart b'] 0 (u₁ + u₂) := by
              ext q; fin_cases q <;> rfl
            have h0 : ![u₁, ∑ b', yPart b'] =
                Function.update ![u₁, ∑ b', yPart b'] 0 u₁ := by
              ext q; fin_cases q <;> rfl
            have h1' : ![u₂, ∑ b', yPart b'] =
                Function.update ![u₁, ∑ b', yPart b'] 0 u₂ := by
              ext q; fin_cases q <;> rfl
            rw [heq, AlternatingMap.map_update_add, ← h0, ← h1']
          map_smul' := fun r u ↦ by
            have heq : ![r • u, ∑ b', yPart b'] =
                Function.update ![u, ∑ b', yPart b'] 0 (r • u) := by
              ext q; fin_cases q <;> rfl
            have h0 : ![u, ∑ b', yPart b'] =
                Function.update ![u, ∑ b', yPart b'] 0 u := by
              ext q; fin_cases q <;> rfl
            rw [heq, AlternatingMap.map_update_smul, ← h0, RingHom.id_apply] }
      exact map_sum L xPart Finset.univ
    have h2 : ∀ a : Fin m, exteriorPower.ιMulti K 2 ![xPart a, ∑ b', yPart b'] =
        ∑ b', exteriorPower.ιMulti K 2 ![xPart a, yPart b'] := by
      intro a
      let L : W →ₗ[K] ⋀[K]^2 W :=
        { toFun := fun v ↦ exteriorPower.ιMulti K 2 ![xPart a, v]
          map_add' := fun v₁ v₂ ↦ by
            have heq : ![xPart a, v₁ + v₂] =
                Function.update ![xPart a, v₁] 1 (v₁ + v₂) := by
              ext q; fin_cases q <;> rfl
            have h0 : ![xPart a, v₁] = Function.update ![xPart a, v₁] 1 v₁ := by
              ext q; fin_cases q <;> rfl
            have h1' : ![xPart a, v₂] = Function.update ![xPart a, v₁] 1 v₂ := by
              ext q; fin_cases q <;> rfl
            rw [heq, AlternatingMap.map_update_add, ← h0, ← h1']
          map_smul' := fun r v ↦ by
            have heq : ![xPart a, r • v] =
                Function.update ![xPart a, v] 1 (r • v) := by
              ext q; fin_cases q <;> rfl
            have h0 : ![xPart a, v] = Function.update ![xPart a, v] 1 v := by
              ext q; fin_cases q <;> rfl
            rw [heq, AlternatingMap.map_update_smul, ← h0, RingHom.id_apply] }
      exact map_sum L yPart Finset.univ
    calc xyW = exteriorPower.ιMulti K 2 ![∑ a, xPart a, ∑ b', yPart b'] := by
            rw [← hx_sum, ← hy_sum]
      _ = ∑ a, exteriorPower.ιMulti K 2 ![xPart a, ∑ b', yPart b'] := h1
      _ = ∑ a, ∑ b', exteriorPower.ιMulti K 2 ![xPart a, yPart b'] := by
            refine Finset.sum_congr rfl fun a _ ↦ h2 a
  have hmixed_zero : ∀ {s : Set.powersetCard (Σ i : Fin m, Fin 3) 2},
      (Set.powersetCard.ofFinEmbEquiv.symm s 0).1 ≠
        (Set.powersetCard.ofFinEmbEquiv.symm s 1).1 →
      E.repr xyW s = 0 := by
    intro s hs_ne
    have hle : (⨆ i : Fin m, wedgeSq (Asub i)) ≤ LinearMap.ker (E.coord s) := by
      refine iSup_le fun i ↦ ?_
      intro z hz
      rw [LinearMap.mem_ker, Module.Basis.coord_apply]
      have hnot : (Set.powersetCard.ofFinEmbEquiv.symm s 0).1 ≠ i ∨
          (Set.powersetCard.ofFinEmbEquiv.symm s 1).1 ≠ i := by
        by_contra hboth
        push Not at hboth
        exact hs_ne (hboth.1.trans hboth.2.symm)
      have hz' : z ∈ wedgeSq (⨆ k ∈ ({i} : Set (Fin m)), Asub k) := by
        simpa using hz
      rcases hnot with h0 | h1
      · exact basis_repr_mem_wedgeSq_eq_zero hInt b hz'
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp
            (Set.mem_range_self 0)) (by simpa using h0)
      · exact basis_repr_mem_wedgeSq_eq_zero hInt b hz'
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp
            (Set.mem_range_self 1)) (by simpa using h1)
    exact LinearMap.mem_ker.mp (hle hxyW_mem)
  have hdiag_eq : xyW = ∑ i : Fin m, exteriorPower.ιMulti K 2 ![xPart i, yPart i] := by
    apply E.repr.injective
    ext s
    have hsum_eval :
        ∀ (t : Finset (Fin m))
          (g : Fin m → (Set.powersetCard (Σ i : Fin m, Fin 3) 2 →₀ K)),
        (∑ x ∈ t, g x) s = ∑ x ∈ t, g x s := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha _ => simp [Finset.sum_insert ha]
    let c₀ := Set.powersetCard.ofFinEmbEquiv.symm s 0
    let c₁ := Set.powersetCard.ofFinEmbEquiv.symm s 1
    by_cases hsame : c₀.1 = c₁.1
    · have hrepr_off : ∀ a b' : Fin m, (a ≠ c₀.1 ∨ b' ≠ c₀.1) →
          E.repr (exteriorPower.ιMulti K 2 ![xPart a, yPart b']) s = 0 := by
        intro a b' hab
        rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
        rcases hab with ha | hb'
        · apply Matrix.det_eq_zero_of_row_eq_zero 0
          intro q
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Module.Basis.coord_apply]
          have hq1 : (Set.powersetCard.ofFinEmbEquiv.symm s q).1 = c₀.1 := by
            fin_cases q
            · rfl
            · exact hsame.symm
          exact hInt.collectedBasis_repr_of_mem_ne b (hq1 ▸ ha) (hxPart_mem a)
        · apply Matrix.det_eq_zero_of_row_eq_zero 1
          intro q
          simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Module.Basis.coord_apply]
          have hq1 : (Set.powersetCard.ofFinEmbEquiv.symm s q).1 = c₀.1 := by
            fin_cases q
            · rfl
            · exact hsame.symm
          exact hInt.collectedBasis_repr_of_mem_ne b (hq1 ▸ hb') (hyPart_mem b')
      rw [hxyW_expand, ← Module.Basis.coord_apply, map_sum]
      simp_rw [map_sum, Module.Basis.coord_apply]
      rw [Finset.sum_eq_single c₀.1, Finset.sum_eq_single c₀.1]
      · rw [hsum_eval, Finset.sum_eq_single c₀.1]
        · intro i _ hi
          exact hrepr_off i i (Or.inl hi)
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · intro b' _ hb'
        exact hrepr_off c₀.1 b' (Or.inr hb')
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
      · intro a _ ha
        exact Finset.sum_eq_zero fun b' _ ↦ hrepr_off a b' (Or.inl ha)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [hmixed_zero hsame, ← Module.Basis.coord_apply, map_sum]
      simp_rw [Module.Basis.coord_apply]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : c₀.1 ≠ i ∨ c₁.1 ≠ i := by
        by_contra hboth
        push Not at hboth
        exact hsame (hboth.1.trans hboth.2.symm)
      have hmem : exteriorPower.ιMulti K 2 ![xPart i, yPart i] ∈
          wedgeSq (⨆ k ∈ ({i} : Set (Fin m)), Asub k) := by
        have hxi : xPart i ∈ ⨆ k ∈ ({i} : Set (Fin m)), Asub k :=
          le_biSup Asub (Set.mem_singleton i) (hxPart_mem i)
        have hyi : yPart i ∈ ⨆ k ∈ ({i} : Set (Fin m)), Asub k :=
          le_biSup Asub (Set.mem_singleton i) (hyPart_mem i)
        exact ιMulti_mem_wedgeSq hxi hyi
      rcases hnot with h0 | h1
      · exact basis_repr_mem_wedgeSq_eq_zero hInt b hmem
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp
            (Set.mem_range_self 0)) (by simpa using h0)
      · exact basis_repr_mem_wedgeSq_eq_zero hInt b hmem
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp
            (Set.mem_range_self 1)) (by simpa using h1)
  obtain ⟨i, -, hi_ne⟩ : ∃ i ∈ (Finset.univ : Finset (Fin m)),
      exteriorPower.ιMulti K 2 ![xPart i, yPart i] ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hxyW_ne
    rw [hdiag_eq]
    exact Finset.sum_eq_zero hzero
  have hxy_swap : ∀ {i j : Fin m}, i ≠ j →
      ∀ (p r : Fin 3),
        (b i).repr ⟨xPart i, hxPart_mem i⟩ p * (b j).repr ⟨yPart j, hyPart_mem j⟩ r =
          (b i).repr ⟨yPart i, hyPart_mem i⟩ p * (b j).repr ⟨xPart j, hxPart_mem j⟩ r := by
    intro i j hij p r
    let c₁ : Σ k : Fin m, Fin 3 := ⟨i, p⟩
    let c₂ : Σ k : Fin m, Fin 3 := ⟨j, r⟩
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hij (congrArg Sigma.fst h)
    let s : Set.powersetCard (Σ k : Fin m, Fin 3) 2 :=
      Set.powersetCard.ofCard (Finset.card_pair hc_ne)
    have hs_mem : ∀ q : Fin 2,
        Set.powersetCard.ofFinEmbEquiv.symm s q = c₁ ∨
          Set.powersetCard.ofFinEmbEquiv.symm s q = c₂ := by
      intro q
      have hq := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp
        (Set.mem_range_self q)
      simpa [s, Set.powersetCard.ofCard] using hq
    have hs_lt : Set.powersetCard.ofFinEmbEquiv.symm s 0 <
        Set.powersetCard.ofFinEmbEquiv.symm s 1 :=
      (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
    have hmixed : (Set.powersetCard.ofFinEmbEquiv.symm s 0).1 ≠
        (Set.powersetCard.ofFinEmbEquiv.symm s 1).1 := by
      rcases hs_mem 0 with h0 | h0 <;> rcases hs_mem 1 with h1 | h1
      · rw [h0, h1] at hs_lt
        exact False.elim (lt_irrefl _ hs_lt)
      · rw [h0, h1]
        exact hij
      · rw [h0, h1]
        exact hij.symm
      · rw [h0, h1] at hs_lt
        exact False.elim (lt_irrefl _ hs_lt)
    have h0 := hmixed_zero hmixed
    rw [hxyW_expand, ← Module.Basis.coord_apply, map_sum] at h0
    simp_rw [map_sum, Module.Basis.coord_apply] at h0
    have hkill : ∀ a b' : Fin m, (a, b') ≠ (i, j) → (a, b') ≠ (j, i) →
        E.repr (exteriorPower.ιMulti K 2 ![xPart a, yPart b']) s = 0 := by
      intro a b' hab₁ hab₂
      have hnot : i ∉ ({a, b'} : Set (Fin m)) ∨ j ∉ ({a, b'} : Set (Fin m)) := by
        by_contra hboth
        push Not at hboth
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hboth
        rcases hboth.1 with rfl | rfl <;> rcases hboth.2 with h2 | h2
        · exact hij h2.symm
        · exact hab₁ (by simp [h2])
        · exact hab₂ (by simp [h2])
        · exact hij h2.symm
      have hmem : exteriorPower.ιMulti K 2 ![xPart a, yPart b'] ∈
          wedgeSq (⨆ k ∈ ({a, b'} : Set (Fin m)), Asub k) := by
        have hxa : xPart a ∈ ⨆ k ∈ ({a, b'} : Set (Fin m)), Asub k :=
          le_biSup Asub (Set.mem_insert a _) (hxPart_mem a)
        have hyb : yPart b' ∈ ⨆ k ∈ ({a, b'} : Set (Fin m)), Asub k :=
          le_biSup Asub (Set.mem_insert_of_mem a (Set.mem_singleton b')) (hyPart_mem b')
        exact ιMulti_mem_wedgeSq hxa hyb
      have hc₁_mem : c₁ ∈ s := by simp [s, Set.powersetCard.ofCard]
      have hc₂_mem : c₂ ∈ s := by simp [s, Set.powersetCard.ofCard]
      rcases hnot with hiS | hjS
      · exact basis_repr_mem_wedgeSq_eq_zero hInt b hmem hc₁_mem hiS
      · exact basis_repr_mem_wedgeSq_eq_zero hInt b hmem hc₂_mem hjS
    have hsum_pair :
        (∑ a : Fin m, ∑ b' : Fin m, E.repr (exteriorPower.ιMulti K 2 ![xPart a, yPart b']) s) =
          E.repr (exteriorPower.ιMulti K 2 ![xPart i, yPart j]) s +
            E.repr (exteriorPower.ιMulti K 2 ![xPart j, yPart i]) s := by
      rw [Finset.sum_eq_add i j hij]
      · congr 1
        · rw [Finset.sum_eq_single j]
          · intro b' _ hb'
            exact hkill i b' (fun h ↦ hb' (congrArg Prod.snd h)) (fun h ↦ hij (congrArg Prod.fst h))
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · rw [Finset.sum_eq_single i]
          · intro b' _ hb'
            exact hkill j b' (fun h ↦ hij (congrArg Prod.fst h).symm)
              (fun h ↦ hb' (congrArg Prod.snd h))
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro a _ hai
        exact Finset.sum_eq_zero fun b' _ ↦
          hkill a b' (fun h ↦ hai.1 (congrArg Prod.fst h)) (fun h ↦ hai.2 (congrArg Prod.fst h))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum_pair] at h0
    have hswap : exteriorPower.ιMulti K 2 ![xPart j, yPart i] =
        -exteriorPower.ιMulti K 2 ![yPart i, xPart j] := by
      have hcomp : ![xPart j, yPart i] = ![yPart i, xPart j] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
        ext q
        fin_cases q <;> rfl
      rw [hcomp, AlternatingMap.map_perm]
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rw [hswap, map_neg, Finsupp.neg_apply, add_neg_eq_zero] at h0
    have heval : ∀ (u v : W) (hu : u ∈ Asub i) (hv : v ∈ Asub j),
        E.repr (exteriorPower.ιMulti K 2 ![u, v]) s =
          if c₁ < c₂ then
            (b i).repr ⟨u, hu⟩ p * (b j).repr ⟨v, hv⟩ r
          else
            -((b i).repr ⟨u, hu⟩ p * (b j).repr ⟨v, hv⟩ r) := by
      intro u v hu hv
      rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
      split_ifs with hlt
      · have h0' : Set.powersetCard.ofFinEmbEquiv.symm s 0 = c₁ := by
          rcases hs_mem 0 with h | h
          · exact h
          · rcases hs_mem 1 with h1 | h1
            · rw [h, h1] at hs_lt; exact False.elim (lt_asymm hlt hs_lt)
            · rw [h, h1] at hs_lt; exact False.elim (lt_irrefl _ hs_lt)
        have h1' : Set.powersetCard.ofFinEmbEquiv.symm s 1 = c₂ := by
          rcases hs_mem 1 with h | h
          · rw [h0', h] at hs_lt; exact False.elim (lt_irrefl _ hs_lt)
          · exact h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Module.Basis.coord_apply, h0', h1']
        rw [hInt.collectedBasis_repr_of_mem b hu, hInt.collectedBasis_repr_of_mem b hv,
          hInt.collectedBasis_repr_of_mem_ne b hij hu,
          hInt.collectedBasis_repr_of_mem_ne b hij.symm hv]
        ring
      · have hgt : c₂ < c₁ := (lt_or_gt_of_ne hc_ne).resolve_left hlt
        have h0' : Set.powersetCard.ofFinEmbEquiv.symm s 0 = c₂ := by
          rcases hs_mem 0 with h | h
          · rcases hs_mem 1 with h1 | h1
            · rw [h, h1] at hs_lt; exact False.elim (lt_irrefl _ hs_lt)
            · rw [h, h1] at hs_lt; exact False.elim (lt_asymm hgt hs_lt)
          · exact h
        have h1' : Set.powersetCard.ofFinEmbEquiv.symm s 1 = c₁ := by
          rcases hs_mem 1 with h | h
          · exact h
          · rw [h0', h] at hs_lt; exact False.elim (lt_irrefl _ hs_lt)
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Module.Basis.coord_apply, h0', h1']
        rw [hInt.collectedBasis_repr_of_mem b hu, hInt.collectedBasis_repr_of_mem b hv,
          hInt.collectedBasis_repr_of_mem_ne b hij hu,
          hInt.collectedBasis_repr_of_mem_ne b hij.symm hv]
        ring
    rw [heval (xPart i) (yPart j) (hxPart_mem i) (hyPart_mem j),
      heval (yPart i) (xPart j) (hyPart_mem i) (hxPart_mem j)] at h0
    split_ifs at h0
    · exact h0
    · exact neg_inj.mp h0
  have hother_zero : ∀ j : Fin m, j ≠ i → xPart j = 0 ∧ yPart j = 0 := by
    intro j hji
    have hcoeff_zero : ∀ r : Fin 3,
        (b j).repr ⟨yPart j, hyPart_mem j⟩ r = 0 ∧
          (b j).repr ⟨xPart j, hxPart_mem j⟩ r = 0 := by
      intro r
      let α := (b j).repr ⟨yPart j, hyPart_mem j⟩ r
      let β := (b j).repr ⟨xPart j, hxPart_mem j⟩ r
      have hsmul : α • (⟨xPart i, hxPart_mem i⟩ : Asub i) =
          β • (⟨yPart i, hyPart_mem i⟩ : Asub i) := by
        apply (b i).repr.injective
        ext p
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm α, mul_comm β]
        exact hxy_swap hji.symm p r
      have hsmulW : α • xPart i = β • yPart i := congrArg Subtype.val hsmul
      exact eq_zero_of_smul_eq_of_ιMulti_ne_zero hsmulW hi_ne
    have hy0 : (⟨yPart j, hyPart_mem j⟩ : Asub j) = 0 := by
      apply (b j).repr.injective
      ext r
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact (hcoeff_zero r).1
    have hx0 : (⟨xPart j, hxPart_mem j⟩ : Asub j) = 0 := by
      apply (b j).repr.injective
      ext r
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact (hcoeff_zero r).2
    exact ⟨congrArg Subtype.val hx0, congrArg Subtype.val hy0⟩
  refine ⟨i, ?_, ?_⟩
  · have hx_eq : xW = xPart i := by
      rw [hx_sum, Finset.sum_eq_single i]
      · intro j _ hji; exact (hother_zero j hji).1
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hxi : xW ∈ Asub i := hx_eq ▸ hxPart_mem i
    exact hxi
  · have hy_eq : yW = yPart i := by
      rw [hy_sum, Finset.sum_eq_single i]
      · intro j _ hji; exact (hother_zero j hji).2
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hyi : yW ∈ Asub i := hy_eq ▸ hyPart_mem i
    exact hyi

private lemma false_of_r_zero_wedgeSq_le {m : ℕ}
    {H : Fin (m + 1) → Submodule K V}
    (hInj : Function.Injective H)
    (hIndep : iSupIndep (fun i : Fin m ↦ H i.castSucc))
    (hdim : ∀ i, Module.finrank K (H i) = 3)
    (hsub : H (Fin.last m) ≤ ⨆ i : Fin m, H i.castSucc)
    (hwedge : wedgeSq (H (Fin.last m)) ≤ ⨆ i : Fin m, wedgeSq (H i.castSucc)) :
    False := by
  let bLast := Module.finBasisOfFinrankEq K (H (Fin.last m)) (hdim (Fin.last m))
  let x : V := bLast 0
  let y₀ : V := bLast 1
  have hx_mem : x ∈ H (Fin.last m) := (bLast 0).2
  have hx0 : x ≠ 0 := by
    intro hx0
    apply bLast.ne_zero 0
    exact Subtype.ext hx0
  have hy₀_mem : y₀ ∈ H (Fin.last m) := (bLast 1).2
  have hy₀_not : y₀ ∉ K ∙ x := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hsub_eq : c • bLast 0 = bLast 1 := Subtype.ext hc
    have hc1 := bLast.linearIndependent
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hrepr := congrArg (fun z ↦ bLast.repr z 1) hsub_eq
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply, h01, ↓reduceIte, mul_zero] at hrepr
    exact zero_ne_one hrepr
  have hxy₀_ne : exteriorPower.ιMulti K 2 ![x, y₀] ≠ 0 :=
    ιMulti_pair_ne_zero_of_not_smul hx0 hy₀_not
  obtain ⟨i₀, hxi₀, _⟩ :=
    pair_mem_same_summand_of_wedgeSq_le hIndep hdim hsub hwedge hx_mem hy₀_mem hxy₀_ne
  have hle : H (Fin.last m) ≤ H i₀.castSucc := by
    intro y hy
    by_cases hyx : y ∈ K ∙ x
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
      exact (H i₀.castSucc).smul_mem c hxi₀
    · have hxy_ne := ιMulti_pair_ne_zero_of_not_smul hx0 hyx
      obtain ⟨i, hxi, hyi⟩ :=
        pair_mem_same_summand_of_wedgeSq_le hIndep hdim hsub hwedge hx_mem hy hxy_ne
      have hii₀ : i = i₀ := by
        by_contra hne
        have hdisj := hIndep.pairwiseDisjoint hne
        exact hx0 ((Submodule.disjoint_def.mp hdisj) x hxi hxi₀)
      exact hii₀ ▸ hyi
  have heq : H (Fin.last m) = H i₀.castSucc :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hdim])
  have hidx : Fin.last m = i₀.castSucc := hInj heq
  exact (Fin.castSucc_lt_last i₀).ne hidx.symm

private lemma lem_H_i_wedge_H_i_ind (k : ℕ) :
    ∀ (H : Fin k → Submodule K V),
      Function.Injective H →
      (∀ i, Module.finrank K (H i) = 3) →
      Module.finrank K ↥(⨆ i, H i) ≤ Module.finrank K ↥(⨆ i, wedgeSq (H i)) ∧
        (Module.finrank K ↥(⨆ i, wedgeSq (H i)) = Module.finrank K ↥(⨆ i, H i) →
          iSupIndep H) := by
  induction k with
  | zero =>
    intro H _ _
    have hbot : (⨆ i : Fin 0, H i) = ⊥ := iSup_of_empty _
    rw [hbot, finrank_bot]
    exact ⟨Nat.zero_le _, fun _ i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro H hInj hdim
    let H' : Fin m → Submodule K V := fun i ↦ H i.castSucc
    have hInj' : Function.Injective H' := hInj.comp (Fin.castSucc_injective m)
    have hdim' : ∀ i, Module.finrank K (H' i) = 3 := fun i ↦ hdim i.castSucc
    obtain ⟨hIH_le, hIH_eq⟩ := ih H' hInj' hdim'
    let W := ⨆ i : Fin m, H' i
    let U := ⨆ i : Fin (m + 1), H i
    let SW := ⨆ i : Fin m, wedgeSq (H' i)
    let SU := ⨆ i : Fin (m + 1), wedgeSq (H i)
    have hIH_le' : Module.finrank K W ≤ Module.finrank K SW := hIH_le
    have hIH_eq' : Module.finrank K SW = Module.finrank K W → iSupIndep H' := hIH_eq
    have hU_eq : U = W ⊔ H (Fin.last m) := iSup_fin_succ_last H
    have hSU_eq : SU = SW ⊔ wedgeSq (H (Fin.last m)) :=
      iSup_fin_succ_last (fun i ↦ wedgeSq (H i))
    have hdim_U : Module.finrank K U + Module.finrank K ↥(W ⊓ H (Fin.last m)) =
        Module.finrank K W + 3 := by
      rw [hU_eq, Submodule.finrank_sup_add_finrank_inf_eq, hdim (Fin.last m)]
    have hdim_SU : Module.finrank K SU + Module.finrank K ↥(SW ⊓ wedgeSq (H (Fin.last m))) =
        Module.finrank K SW + 3 := by
      rw [hSU_eq, Submodule.finrank_sup_add_finrank_inf_eq, finrank_wedgeSq, hdim (Fin.last m)]
      rfl
    have h_inter_le :
        Module.finrank K ↥(SW ⊓ wedgeSq (H (Fin.last m))) ≤
          (Module.finrank K ↥(W ⊓ H (Fin.last m))).choose 2 := by
      have hSW_le : SW ≤ wedgeSq W := iSup_wedgeSq_le H'
      have hmono : SW ⊓ wedgeSq (H (Fin.last m)) ≤ wedgeSq W ⊓ wedgeSq (H (Fin.last m)) :=
        inf_le_inf_right _ hSW_le
      calc Module.finrank K ↥(SW ⊓ wedgeSq (H (Fin.last m)))
          ≤ Module.finrank K ↥(wedgeSq W ⊓ wedgeSq (H (Fin.last m))) :=
            Submodule.finrank_mono hmono
        _ = Module.finrank K (wedgeSq (W ⊓ H (Fin.last m))) := by
            rw [wedgeSq_inf]
        _ = (Module.finrank K ↥(W ⊓ H (Fin.last m))).choose 2 := finrank_wedgeSq _
    have h_d_le : Module.finrank K ↥(W ⊓ H (Fin.last m)) ≤ 3 := by
      calc Module.finrank K ↥(W ⊓ H (Fin.last m))
          ≤ Module.finrank K (H (Fin.last m)) := Submodule.finrank_mono inf_le_right
        _ = 3 := hdim (Fin.last m)
    rcases Nat.lt_trichotomy (Module.finrank K ↥(W ⊓ H (Fin.last m))) 2 with h01 | h2 | h3
    · have hc : (Module.finrank K ↥(W ⊓ H (Fin.last m))).choose 2 = 0 :=
        Nat.choose_eq_zero_of_lt h01
      have hSW_inter : Module.finrank K ↥(SW ⊓ wedgeSq (H (Fin.last m))) = 0 := by omega
      have hSU_val : Module.finrank K SU = Module.finrank K SW + 3 := by omega
      have h_le : Module.finrank K U ≤ Module.finrank K SU := by omega
      refine ⟨h_le, fun heq ↦ ?_⟩
      have heq' : Module.finrank K SU = Module.finrank K U := heq
      have hd0 : Module.finrank K ↥(W ⊓ H (Fin.last m)) = 0 := by omega
      have hSW_eq : Module.finrank K SW = Module.finrank K W := by omega
      have hIndep' : iSupIndep H' := hIH_eq' hSW_eq
      have hW_dim : Module.finrank K W = 3 * m :=
        (finrank_iSup_eq_three_mul_iff H' hdim').mpr hIndep'
      have hU_dim : Module.finrank K U = 3 * (m + 1) := by omega
      exact (finrank_iSup_eq_three_mul_iff H hdim).mp hU_dim
    · have hc : (Module.finrank K ↥(W ⊓ H (Fin.last m))).choose 2 = 1 := by
        rw [h2]
        decide
      have hSW_inter : Module.finrank K ↥(SW ⊓ wedgeSq (H (Fin.last m))) ≤ 1 := by omega
      have h_strict : Module.finrank K U + 1 ≤ Module.finrank K SU := by omega
      refine ⟨Nat.le_of_succ_le h_strict, fun heq ↦ False.elim ?_⟩
      have heq' : Module.finrank K SU = Module.finrank K U := heq
      omega
    · have hd3 : Module.finrank K ↥(W ⊓ H (Fin.last m)) = 3 := by omega
      have hsub : H (Fin.last m) ≤ W := by
        have hinf_eq : W ⊓ H (Fin.last m) = H (Fin.last m) :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (hd3.trans (hdim (Fin.last m)).symm)
        exact inf_eq_right.mp hinf_eq
      have hU_eq_W : U = W := by rw [hU_eq, sup_eq_left.mpr hsub]
      have hSW_le_SU : SW ≤ SU := hSU_eq ▸ le_sup_left
      have hSW_dim_le_SU : Module.finrank K SW ≤ Module.finrank K SU :=
        Submodule.finrank_mono hSW_le_SU
      have h_le : Module.finrank K U ≤ Module.finrank K SU := by
        rw [hU_eq_W]
        exact hIH_le'.trans hSW_dim_le_SU
      refine ⟨h_le, fun heq ↦ ?_⟩
      have heq' : Module.finrank K SU = Module.finrank K U := heq
      have heq_W : Module.finrank K SW = Module.finrank K W := by
        rw [hU_eq_W] at heq'
        omega
      have heq_SU : Module.finrank K SW = Module.finrank K SU := by
        rw [hU_eq_W] at heq'
        omega
      have hSW_eq_SU : SW = SU := Submodule.eq_of_le_of_finrank_eq hSW_le_SU heq_SU
      have hwedge_le : wedgeSq (H (Fin.last m)) ≤ SW := by
        rw [hSW_eq_SU, hSU_eq]
        exact le_sup_right
      exact False.elim (false_of_r_zero_wedgeSq_le hInj (hIH_eq' heq_W) hdim hsub hwedge_le)

/-- For distinct $3$-dimensional subspaces $H_1, \dots, H_k \le V$,
$\dim \sum_{i=1}^k H_i \le \dim \sum_{i=1}^k H_i \wedge H_i$. -/
theorem finrank_iSup_le_finrank_iSup_wedgeSq {k : ℕ} (H : Fin k → Submodule K V)
    (hInj : Function.Injective H) (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, H i) ≤ Module.finrank K ↥(⨆ i, wedgeSq (H i)) :=
  (lem_H_i_wedge_H_i_ind k H hInj hdim).1

/-- For distinct $3$-dimensional subspaces $H_1, \dots, H_k \le V$, equality
$\dim \sum_{i=1}^k H_i \wedge H_i = \dim \sum_{i=1}^k H_i$ holds if and only if
$H_1, \dots, H_k$ are linearly independent. -/
theorem finrank_iSup_wedgeSq_eq_iff {k : ℕ} (H : Fin k → Submodule K V)
    (hInj : Function.Injective H) (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, wedgeSq (H i)) = Module.finrank K ↥(⨆ i, H i) ↔
      iSupIndep H := by
  refine ⟨(lem_H_i_wedge_H_i_ind k H hInj hdim).2, fun hIndep ↦ ?_⟩
  have h1 : Module.finrank K ↥(⨆ i, H i) = 3 * k :=
    (finrank_iSup_eq_three_mul_iff H hdim).mpr hIndep
  have h2 : Module.finrank K ↥(⨆ i, wedgeSq (H i)) ≤ 3 * k :=
    finrank_iSup_wedgeSq_le_three_mul H hdim
  have h3 : Module.finrank K ↥(⨆ i, H i) ≤ Module.finrank K ↥(⨆ i, wedgeSq (H i)) :=
    finrank_iSup_le_finrank_iSup_wedgeSq H hInj hdim
  omega

/-- For distinct $3$-dimensional subspaces $H_1, \dots, H_k \le V$, equality
$\dim \sum_{i=1}^k H_i \wedge H_i = \dim \sum_{i=1}^k H_i$ holds if and only if
$\dim \sum_{i=1}^k H_i = 3k$. -/
theorem finrank_iSup_wedgeSq_eq_iff_finrank_eq_three_mul {k : ℕ} (H : Fin k → Submodule K V)
    (hInj : Function.Injective H) (hdim : ∀ i, Module.finrank K (H i) = 3) :
    Module.finrank K ↥(⨆ i, wedgeSq (H i)) = Module.finrank K ↥(⨆ i, H i) ↔
      Module.finrank K ↥(⨆ i, H i) = 3 * k :=
  (finrank_iSup_wedgeSq_eq_iff H hInj hdim).trans (finrank_iSup_eq_three_mul_iff H hdim).symm

/-- If distinct $3$-dimensional subspaces $H_1, \dots, H_k \le V$ are not independent, then
$\dim \sum_{i=1}^k H_i + 1 \le \dim \sum_{i=1}^k H_i \wedge H_i$. -/
theorem finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_not_iSupIndep {k : ℕ}
    (H : Fin k → Submodule K V) (hInj : Function.Injective H)
    (hdim : ∀ i, Module.finrank K (H i) = 3) (hnot : ¬ iSupIndep H) :
    Module.finrank K ↥(⨆ i, H i) + 1 ≤ Module.finrank K ↥(⨆ i, wedgeSq (H i)) := by
  have hle := finrank_iSup_le_finrank_iSup_wedgeSq H hInj hdim
  have hne : Module.finrank K ↥(⨆ i, wedgeSq (H i)) ≠ Module.finrank K ↥(⨆ i, H i) := by
    rw [ne_eq, finrank_iSup_wedgeSq_eq_iff H hInj hdim]
    exact hnot
  omega

/-- If distinct $3$-dimensional subspaces $H_1, \dots, H_k \le V$ satisfy
$\dim \sum_{i=1}^k H_i < 3k$, then
$\dim \sum_{i=1}^k H_i + 1 \le \dim \sum_{i=1}^k H_i \wedge H_i$. -/
theorem finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_finrank_lt {k : ℕ}
    (H : Fin k → Submodule K V) (hInj : Function.Injective H)
    (hdim : ∀ i, Module.finrank K (H i) = 3)
    (hlt : Module.finrank K ↥(⨆ i, H i) < 3 * k) :
    Module.finrank K ↥(⨆ i, H i) + 1 ≤ Module.finrank K ↥(⨆ i, wedgeSq (H i)) :=
  finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_not_iSupIndep H hInj hdim
    ((finrank_iSup_lt_three_mul_iff H hdim).mp hlt)

end FiniteDimensionalLemmas

end Papers.arxiv_2502_05821
