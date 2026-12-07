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

public import Papers.arxiv_2508_15628.DualityAndTypes
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Extension of Finite-Dimensional Grassmann Automorphisms (Section 3.2, Remark 8)

This module formalizes Remark 8 in Section 3.2 of Alan Guimarães, *Interplay between
$\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey*
(`arXiv:2508.15628`, lines 472–489):

- Canonical embeddings `embedFinLin` and `embedFinExterior` of `ExteriorAlgebra F (Fin n → F)`
  into `ExteriorAlgebra F L`, and extension `finExtGenMap` of an automorphism $\varphi_0$ on
  $e_1, \dots, e_n$ by tail signs $s(i) e_i$ ($i > n$).
- `remark_finDimExtension_isAlgHom_iff` and `remark_finDimExtension_isAlgEquiv_iff`: sorted
  linear extension defines an `F`-algebra endomorphism—and in fact an `F`-algebra
  automorphism—iff $\varphi_0(e_j) \in E_{(1)}$ for all $1 \le j \le n$.
- `remark_finDimExtension_involutive`: if additionally $\varphi_0^2 = \mathrm{id}$, the extension
  is an involutive `F`-algebra automorphism.

## Main declarations

- `Papers.arxiv_2508_15628.embedFinLin`, `Papers.arxiv_2508_15628.embedFinExterior`,
  `Papers.arxiv_2508_15628.embedFinExterior_injective`,
  `Papers.arxiv_2508_15628.finExtGenMap`: embeddings and generator extension map.
- `Papers.arxiv_2508_15628.remark_finDimExtension_isAlgHom_iff`,
  `Papers.arxiv_2508_15628.remark_finDimExtension_isAlgEquiv_iff`,
  `Papers.arxiv_2508_15628.remark_finDimExtension_involutive`: Remark 8 characterization of
  algebra endomorphisms, algebra automorphisms, and order-2 preservation.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.2, Remark 8 (lines 472–489): finite-dimensional extension criterion and order-2
  preservation — `embedFinLin`, `embedFinExterior`, `finExtGenMap`,
  `remark_finDimExtension_isAlgHom_iff`, `remark_finDimExtension_isAlgEquiv_iff`,
  `remark_finDimExtension_involutive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15628

/-! ### Finite-dimensional extension remark (Section 3.2, Remark 8, lines 472–489) -/

section Type2Remark

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

private lemma fin_ext_of_succPNat {n : ℕ} (j : Fin n) {h} :
    (⟨(Nat.succPNat j.1 : ℕ) - 1, h⟩ : Fin n) = j := by
  ext
  dsimp only
  rw [Nat.succPNat_coe]
  exact Nat.add_sub_cancel j.1 1

private lemma pnat_ext_of_sub_one {n : ℕ} (i : ℕ+) {h} :
    Nat.succPNat (⟨(i : ℕ) - 1, h⟩ : Fin n).1 = i := by
  apply PNat.eq
  change (Nat.succPNat ((i : ℕ) - 1) : ℕ) = (i : ℕ)
  rw [Nat.succPNat_coe]
  exact Nat.sub_add_cancel i.pos

/-- The canonical `F`-linear embedding `(Fin n → F) →ₗ[F] L` sending `Pi.single j 1` to
`b (Nat.succPNat j.1)`. -/
@[expose] noncomputable def embedFinLin (b : Module.Basis ℕ+ F L) (n : ℕ) : (Fin n → F) →ₗ[F] L :=
  (Pi.basisFun F (Fin n)).constr F fun j ↦ b (Nat.succPNat j.1)

/-- The canonical `F`-algebra embedding `ExteriorAlgebra F (Fin n → F) →ₐ[F] ExteriorAlgebra F L`
sending the `j`-th generator to `grassmannGen b (Nat.succPNat j.1)`. -/
@[expose] noncomputable def embedFinExterior (b : Module.Basis ℕ+ F L) (n : ℕ) :
    ExteriorAlgebra F (Fin n → F) →ₐ[F] ExteriorAlgebra F L :=
  ExteriorAlgebra.map (embedFinLin b n)

/-- Definitional unfolding of `embedFinExterior`. -/
theorem embedFinExterior_def (b : Module.Basis ℕ+ F L) (n : ℕ) :
    embedFinExterior b n = ExteriorAlgebra.map (embedFinLin b n) := rfl

@[simp, grind =]
theorem embedFinExterior_ι_single (b : Module.Basis ℕ+ F L) (n : ℕ) (j : Fin n) :
    embedFinExterior b n (ExteriorAlgebra.ι F (Pi.single j 1)) =
      grassmannGen b (Nat.succPNat j.1) := by
  rw [embedFinExterior_def, ExteriorAlgebra.map_apply_ι, embedFinLin,
    ← Pi.basisFun_apply F (Fin n) j, Module.Basis.constr_basis, grassmannGen_def]

/-- `embedFinExterior b n` is injective on `ExteriorAlgebra F (Fin n → F)`. -/
theorem embedFinExterior_injective (b : Module.Basis ℕ+ F L) (n : ℕ) :
    Function.Injective (embedFinExterior b n) := by
  let proj : L →ₗ[F] (Fin n → F) :=
    b.constr F fun i ↦ if hi : (i : ℕ) ≤ n then
      Pi.single ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ 1 else 0
  have hcomp : (ExteriorAlgebra.map proj).comp (embedFinExterior b n) =
      AlgHom.id F (ExteriorAlgebra F (Fin n → F)) := by
    refine ExteriorAlgebra.hom_ext_basis (Pi.basisFun F (Fin n)) fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, Pi.basisFun_apply, embedFinExterior_ι_single,
      grassmannGen_def, ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis]
    simp
  exact Function.LeftInverse.injective fun x ↦ AlgHom.congr_fun hcomp x

/-- Generator assignment `ψ(e_i)` extending a finite-dimensional automorphism `φ₀` on
`1 ≤ i ≤ n` by tail signs `s i ∈ {±1}` for `i > n`. -/
@[expose] noncomputable def finExtGenMap (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ) (i : ℕ+) : ExteriorAlgebra F L :=
  if hi : (i : ℕ) ≤ n then
    embedFinExterior b n
      (φ₀ (ExteriorAlgebra.ι F (Pi.single ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ 1)))
  else
    (s i : F) • grassmannGen b i

/-- Definitional unfolding of `finExtGenMap`. -/
theorem finExtGenMap_def (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ) (i : ℕ+) :
    finExtGenMap b n φ₀ s i =
      if hi : (i : ℕ) ≤ n then
        embedFinExterior b n
          (φ₀ (ExteriorAlgebra.ι F (Pi.single ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ 1)))
      else
        (s i : F) • grassmannGen b i := rfl

@[simp, grind =]
theorem finExtGenMap_of_le (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ) {i : ℕ+} (hi : (i : ℕ) ≤ n) :
    finExtGenMap b n φ₀ s i =
      embedFinExterior b n
        (φ₀ (ExteriorAlgebra.ι F (Pi.single ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ 1))) := by
  simp [finExtGenMap_def, hi]

@[simp, grind =]
theorem finExtGenMap_of_gt (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ) {i : ℕ+} (hi : ¬ (i : ℕ) ≤ n) :
    finExtGenMap b n φ₀ s i = (s i : F) • grassmannGen b i := by
  simp [finExtGenMap_def, hi]

private def antiCommSubmodule (z : ExteriorAlgebra F L) : Submodule F (ExteriorAlgebra F L) where
  carrier := {w : ExteriorAlgebra F L | w * z + z * w = 0}
  zero_mem' := by simp
  add_mem' {w₁ w₂} h₁ h₂ := by
    change (w₁ + w₂) * z + z * (w₁ + w₂) = 0
    calc
      (w₁ + w₂) * z + z * (w₁ + w₂)
          = (w₁ * z + w₂ * z) + (z * w₁ + z * w₂) := by rw [add_mul, mul_add]
      _ = (w₁ * z + z * w₁) + (w₂ * z + z * w₂) := by
        rw [add_assoc, add_left_comm (w₂ * z), ← add_assoc]
      _ = 0 := by rw [h₁, h₂, add_zero]
  smul_mem' c {w} hw := by
    change (c • w) * z + z * (c • w) = 0
    calc
      (c • w) * z + z * (c • w) = c • (w * z + z * w) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_add]
      _ = 0 := by rw [hw, smul_zero]

private def commSubmodule (z : ExteriorAlgebra F L) : Submodule F (ExteriorAlgebra F L) where
  carrier := {w : ExteriorAlgebra F L | w * z = z * w}
  zero_mem' := by simp
  add_mem' {w₁ w₂} h₁ h₂ := by
    change (w₁ + w₂) * z = z * (w₁ + w₂)
    calc
      (w₁ + w₂) * z = w₁ * z + w₂ * z := add_mul w₁ w₂ z
      _ = z * w₁ + z * w₂ := by rw [h₁, h₂]
      _ = z * (w₁ + w₂) := (mul_add z w₁ w₂).symm
  smul_mem' c {w} hw := by
    change (c • w) * z = z * (c • w)
    rw [smul_mul_assoc, mul_smul_comm, hw]

private lemma list_prod_comm_or_antiComm (z : ExteriorAlgebra F L)
    (l : List (ExteriorAlgebra F L)) (hl : ∀ u ∈ l, u * z + z * u = 0) :
    (Even l.length → l.prod * z = z * l.prod) ∧
      (Odd l.length → l.prod * z + z * l.prod = 0) := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ by simp, fun hodd ↦ by simp at hodd⟩
  | cons u tl ih =>
    have hu : u * z = -(z * u) := eq_neg_of_add_eq_zero_left (hl u List.mem_cons_self)
    obtain ⟨ihe, iho⟩ := ih fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · have htodd : Odd tl.length := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have htl : tl.prod * z = -(z * tl.prod) := eq_neg_of_add_eq_zero_left (iho htodd)
      calc
        (u :: tl).prod * z = u * (tl.prod * z) := by simp [mul_assoc]
        _ = u * -(z * tl.prod) := by rw [htl]
        _ = -((u * z) * tl.prod) := by rw [mul_neg, mul_assoc]
        _ = -(-(z * u) * tl.prod) := by rw [hu]
        _ = z * (u :: tl).prod := by simp [mul_assoc]
    · have hteven : Even tl.length := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have htl : tl.prod * z = z * tl.prod := ihe hteven
      have hprod : (u :: tl).prod * z = -(z * (u :: tl).prod) := by
        calc
          (u :: tl).prod * z = u * (tl.prod * z) := by simp [mul_assoc]
          _ = u * (z * tl.prod) := by rw [htl]
          _ = (u * z) * tl.prod := by rw [mul_assoc]
          _ = -(z * u) * tl.prod := by rw [hu]
          _ = -(z * (u :: tl).prod) := by simp [mul_assoc]
      exact add_eq_zero_iff_eq_neg.mpr hprod

private lemma embedFinExterior_basis_eq_prod (b : Module.Basis ℕ+ F L) (n : ℕ)
    (t : Finset (Fin n)) :
    embedFinExterior b n ((Pi.basisFun F (Fin n)).ExteriorAlgebra t) =
      ((t.sort (· ≤ ·)).map fun j : Fin n ↦ grassmannGen b (Nat.succPNat j.1)).prod := by
  rw [(Pi.basisFun F (Fin n)).exteriorAlgebra_eq_prod_map_sort, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, Pi.basisFun_apply, embedFinExterior_ι_single]

private lemma embedFinExterior_odd_antiComm (b : Module.Basis ℕ+ F L) (n : ℕ)
    {y : ExteriorAlgebra F (Fin n → F)} (hy : y ∈ canonicalGrassmannGrading F (Fin n → F) 1)
    {i : ℕ+} (_hi : ¬ (i : ℕ) ≤ n) :
    embedFinExterior b n y * grassmannGen b i +
      grassmannGen b i * embedFinExterior b n y = 0 := by
  change embedFinExterior b n y ∈ antiCommSubmodule (grassmannGen b i)
  rw [canonicalGrassmannGrading_one_eq_span (Pi.basisFun F (Fin n))] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht_odd, rfl⟩ := hx
    change embedFinExterior b n ((Pi.basisFun F (Fin n)).ExteriorAlgebra t) * grassmannGen b i +
      grassmannGen b i * embedFinExterior b n ((Pi.basisFun F (Fin n)).ExteriorAlgebra t) = 0
    rw [embedFinExterior_basis_eq_prod]
    refine (list_prod_comm_or_antiComm (grassmannGen b i) _ fun u hu ↦ ?_).2 ?_
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      exact grassmannGen_mul_add b _ i
    · simpa [Finset.length_sort] using ht_odd
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact (antiCommSubmodule (grassmannGen b i)).add_mem ih₁ ih₂
  | smul c x _ ih =>
    rw [map_smul]
    exact (antiCommSubmodule (grassmannGen b i)).smul_mem c ih

private lemma embedFinExterior_even_comm (b : Module.Basis ℕ+ F L) (n : ℕ)
    {y : ExteriorAlgebra F (Fin n → F)} (hy : y ∈ canonicalGrassmannGrading F (Fin n → F) 0)
    {i : ℕ+} (_hi : ¬ (i : ℕ) ≤ n) :
    embedFinExterior b n y * grassmannGen b i = grassmannGen b i * embedFinExterior b n y := by
  change embedFinExterior b n y ∈ commSubmodule (grassmannGen b i)
  rw [canonicalGrassmannGrading_zero_eq_span (Pi.basisFun F (Fin n))] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht_even, rfl⟩ := hx
    change embedFinExterior b n ((Pi.basisFun F (Fin n)).ExteriorAlgebra t) * grassmannGen b i =
      grassmannGen b i * embedFinExterior b n ((Pi.basisFun F (Fin n)).ExteriorAlgebra t)
    rw [embedFinExterior_basis_eq_prod]
    refine (list_prod_comm_or_antiComm (grassmannGen b i) _ fun u hu ↦ ?_).1 ?_
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      exact grassmannGen_mul_add b _ i
    · simpa [Finset.length_sort] using ht_even
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact (commSubmodule (grassmannGen b i)).add_mem ih₁ ih₂
  | smul c x _ ih =>
    rw [map_smul]
    exact (commSubmodule (grassmannGen b i)).smul_mem c ih

private lemma sort_insert_of_lt {s : Finset ℕ+} {k : ℕ+} (hk : ∀ i ∈ s, i < k) :
    (insert k s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [k] := by
  have hk_notMem : k ∉ s := fun h ↦ lt_irrefl k (hk k h)
  refine (List.Perm.trans (Finset.sort_perm_toList (insert k s) (· ≤ ·)) ?_).eq_of_pairwise
    (fun _ _ _ _ hab hba ↦ le_antisymm hab hba) (Finset.pairwise_sort (insert k s) (· ≤ ·)) ?_
  · exact (Finset.toList_insert hk_notMem).trans
      ((List.Perm.cons k (Finset.sort_perm_toList s (· ≤ ·)).symm).trans
        (List.perm_append_singleton k (s.sort (· ≤ ·))).symm)
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort s (· ≤ ·), List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_sort] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact le_of_lt (hk a ha)

private lemma monomialBasis_mul_gt (b : Module.Basis ℕ+ F L) {s : Finset ℕ+} {k : ℕ+}
    (hk : ∀ i ∈ s, i < k) :
    monomialBasis b s * grassmannGen b k = monomialBasis b (insert k s) := by
  rw [monomialBasis_eq_prod_sort, monomialBasis_eq_prod_sort, sort_insert_of_lt hk,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

private lemma embedFinExterior_mul_gt_eq_zero_imp (b : Module.Basis ℕ+ F L) (n : ℕ)
    {y : ExteriorAlgebra F (Fin n → F)}
    (hmul : embedFinExterior b n y * grassmannGen b (Nat.succPNat n) = 0) :
    y = 0 := by
  classical
  let k₀ : ℕ+ := Nat.succPNat n
  have hmem_span : embedFinExterior b n y ∈
      Submodule.span F {w | ∃ s : Finset ℕ+, (∀ i ∈ s, i < k₀) ∧ monomialBasis b s = w} := by
    have hy : y = ∑ t ∈ ((Pi.basisFun F (Fin n)).ExteriorAlgebra.repr y).support,
        ((Pi.basisFun F (Fin n)).ExteriorAlgebra.repr y t) •
          (Pi.basisFun F (Fin n)).ExteriorAlgebra t := by
      have hlin := (Pi.basisFun F (Fin n)).ExteriorAlgebra.linearCombination_repr y
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    rw [hy, map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    let s : Finset ℕ+ := t.map ⟨fun j : Fin n ↦ Nat.succPNat j.1, fun a b hab ↦
      Fin.ext (Nat.succPNat_injective hab)⟩
    have hs_lt : ∀ i ∈ s, i < k₀ := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
      change (Nat.succPNat j.1 : ℕ) < (Nat.succPNat n : ℕ)
      rw [Nat.succPNat_coe, Nat.succPNat_coe]
      exact Nat.add_lt_add_right j.2 1
    have hemb : embedFinExterior b n ((Pi.basisFun F (Fin n)).ExteriorAlgebra t) =
        monomialBasis b s := by
      rw [embedFinExterior_basis_eq_prod, monomialBasis_eq_prod_sort]
      congr 1
      have hmono : StrictMonoOn (fun j : Fin n ↦ Nat.succPNat j.1) (t : Set (Fin n)) :=
        fun a _ b _ hab ↦ by
          change (Nat.succPNat a.1 : ℕ) < (Nat.succPNat b.1 : ℕ)
          rw [Nat.succPNat_coe, Nat.succPNat_coe]
          exact Nat.add_lt_add_right hab 1
      rw [← hmono.map_finsetSort, List.map_map]
      rfl
    rw [hemb]
    exact Submodule.subset_span ⟨s, hs_lt, rfl⟩
  have hsupp_lt_of_mem : ∀ u ∈ Submodule.span F
      {w | ∃ s : Finset ℕ+, (∀ i ∈ s, i < k₀) ∧ monomialBasis b s = w},
      ∀ t ∈ (b.ExteriorAlgebra.repr u).support, ∀ i ∈ t, i < k₀ := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s', hs', rfl⟩ := hz
      intro t ht
      rw [monomialBasis_def, b.ExteriorAlgebra.repr_self] at ht
      have ht' := Finsupp.support_single_subset ht
      rw [Finset.mem_singleton] at ht'
      subst ht'
      exact hs'
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro t ht
      rw [map_add] at ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h2
      · exact ih₁ t h1
      · exact ih₂ t h2
    | smul c u _ ih =>
      intro t ht
      rw [map_smul] at ht
      exact ih t (Finsupp.support_smul ht)
  have hzero_of_span : ∀ w ∈
      Submodule.span F {w | ∃ s : Finset ℕ+, (∀ i ∈ s, i < k₀) ∧ monomialBasis b s = w},
      w * grassmannGen b k₀ = 0 → w = 0 := by
    intro w hw hwm
    have hcoeff : ∀ s : Finset ℕ+, (∀ i ∈ s, i < k₀) → b.ExteriorAlgebra.repr w s = 0 := by
      intro s hs
      have hwsum : w = ∑ t ∈ (b.ExteriorAlgebra.repr w).support,
          (b.ExteriorAlgebra.repr w t) • monomialBasis b t := by
        have hlin := b.ExteriorAlgebra.linearCombination_repr w
        rw [Finsupp.linearCombination_apply] at hlin
        exact hlin.symm
      have h0 : b.ExteriorAlgebra.repr (w * grassmannGen b k₀) (insert k₀ s) = 0 := by
        rw [hwm, map_zero, Finsupp.zero_apply]
      have hprod : w * grassmannGen b k₀ =
          ∑ t ∈ (b.ExteriorAlgebra.repr w).support,
            (b.ExteriorAlgebra.repr w t) • (monomialBasis b t * grassmannGen b k₀) := by
        conv_lhs => rw [hwsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ smul_mul_assoc _ _ _
      have hsum_apply :
          (∑ t ∈ (b.ExteriorAlgebra.repr w).support,
            b.ExteriorAlgebra.repr
              ((b.ExteriorAlgebra.repr w t) • (monomialBasis b t * grassmannGen b k₀)))
            (insert k₀ s) =
          ∑ t ∈ (b.ExteriorAlgebra.repr w).support,
            b.ExteriorAlgebra.repr
              ((b.ExteriorAlgebra.repr w t) • (monomialBasis b t * grassmannGen b k₀))
              (insert k₀ s) := by
        induction (b.ExteriorAlgebra.repr w).support using Finset.induction_on with
        | empty => simp
        | @insert a u ha _ => simp [Finset.sum_insert ha]
      rw [hprod, map_sum, hsum_apply] at h0
      have hterm : ∀ t ∈ (b.ExteriorAlgebra.repr w).support,
          b.ExteriorAlgebra.repr
            ((b.ExteriorAlgebra.repr w t) • (monomialBasis b t * grassmannGen b k₀))
            (insert k₀ s) =
          if t = s then b.ExteriorAlgebra.repr w s else 0 := by
        intro t ht
        rw [monomialBasis_mul_gt b (hsupp_lt_of_mem w hw t ht), map_smul, monomialBasis_def,
          b.ExteriorAlgebra.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hts : t = s
        · subst hts; simp
        · have hne : insert k₀ t ≠ insert k₀ s := fun hins ↦ hts (by
            ext a
            by_cases hak : a = k₀
            · subst hak
              exact ⟨fun ha ↦ absurd (hsupp_lt_of_mem w hw t ht k₀ ha) (lt_irrefl _),
                fun ha ↦ absurd (hs k₀ ha) (lt_irrefl _)⟩
            · have hmem_iff := congrArg (a ∈ ·) hins
              simp only [Finset.mem_insert, hak, false_or] at hmem_iff
              exact iff_of_eq hmem_iff)
          simp [hne, hts]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      split_ifs at h0 with hmem
      · exact h0
      · exact Finsupp.notMem_support_iff.mp hmem
    have hwsum : w = ∑ s ∈ (b.ExteriorAlgebra.repr w).support,
        (b.ExteriorAlgebra.repr w s) • monomialBasis b s := by
      have hlin := b.ExteriorAlgebra.linearCombination_repr w
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    rw [hwsum, Finset.sum_eq_zero]
    intro s hs
    exact absurd (hcoeff s (hsupp_lt_of_mem w hw s hs)) (Finsupp.mem_support_iff.mp hs)
  exact embedFinExterior_injective b n ((hzero_of_span _ hmem_span hmul).trans (map_zero _).symm)

private lemma finExtGenMap_antiComm_of_odd (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ)
    (hodd : ∀ j : Fin n,
      φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1)
    (i₁ i₂ : ℕ+) :
    finExtGenMap b n φ₀ s i₁ * finExtGenMap b n φ₀ s i₂ +
      finExtGenMap b n φ₀ s i₂ * finExtGenMap b n φ₀ s i₁ = 0 := by
  by_cases h₁ : (i₁ : ℕ) ≤ n <;> by_cases h₂ : (i₂ : ℕ) ≤ n
  · rw [finExtGenMap_of_le b n φ₀ s h₁, finExtGenMap_of_le b n φ₀ s h₂]
    let v₁ : Fin n → F := Pi.single ⟨(i₁ : ℕ) - 1, by have := i₁.pos; omega⟩ 1
    let v₂ : Fin n → F := Pi.single ⟨(i₂ : ℕ) - 1, by have := i₂.pos; omega⟩ 1
    have hι :
        ExteriorAlgebra.ι F v₁ * ExteriorAlgebra.ι F v₂ +
          ExteriorAlgebra.ι F v₂ * ExteriorAlgebra.ι F v₁ = 0 :=
      ExteriorAlgebra.ι_add_mul_swap v₁ v₂
    have hφ :
        φ₀ (ExteriorAlgebra.ι F v₁) * φ₀ (ExteriorAlgebra.ι F v₂) +
          φ₀ (ExteriorAlgebra.ι F v₂) * φ₀ (ExteriorAlgebra.ι F v₁) = 0 := by
      calc
        _ = φ₀ (ExteriorAlgebra.ι F v₁ * ExteriorAlgebra.ι F v₂ +
              ExteriorAlgebra.ι F v₂ * ExteriorAlgebra.ι F v₁) := by
          rw [map_add, map_mul, map_mul]
        _ = 0 := by rw [hι, map_zero]
    calc
      embedFinExterior b n (φ₀ (ExteriorAlgebra.ι F v₁)) *
            embedFinExterior b n (φ₀ (ExteriorAlgebra.ι F v₂)) +
          embedFinExterior b n (φ₀ (ExteriorAlgebra.ι F v₂)) *
            embedFinExterior b n (φ₀ (ExteriorAlgebra.ι F v₁)) =
        embedFinExterior b n
          (φ₀ (ExteriorAlgebra.ι F v₁) * φ₀ (ExteriorAlgebra.ι F v₂) +
            φ₀ (ExteriorAlgebra.ι F v₂) * φ₀ (ExteriorAlgebra.ι F v₁)) := by
        rw [map_add, map_mul, map_mul]
      _ = 0 := by rw [hφ, map_zero]
  · rw [finExtGenMap_of_le b n φ₀ s h₁, finExtGenMap_of_gt b n φ₀ s h₂,
      mul_smul_comm, smul_mul_assoc, ← smul_add,
      embedFinExterior_odd_antiComm b n (hodd _) h₂, smul_zero]
  · rw [finExtGenMap_of_gt b n φ₀ s h₁, finExtGenMap_of_le b n φ₀ s h₂,
      smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm,
      embedFinExterior_odd_antiComm b n (hodd _) h₁, smul_zero]
  · rw [finExtGenMap_of_gt b n φ₀ s h₁, finExtGenMap_of_gt b n φ₀ s h₂,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (s i₂ : F) (s i₁ : F),
      ← smul_add, grassmannGen_mul_add, smul_zero]

/-- Auxiliary endomorphism characterization for **Remark 8** (Section 3.2, lines 472–489):
over a field `F` with `ringChar F ≠ 2`, the sorted linear extension
`linearExtendOnGrassmann b (finExtGenMap b n φ₀ s)` defines an `F`-algebra endomorphism of
`ExteriorAlgebra F L` if and only if $\varphi_0(e_j) \in E_{(1)}$ for every $1 \le j \le n$.
See `remark_finDimExtension_isAlgEquiv_iff` for the full algebra-automorphism equivalence. -/
theorem remark_finDimExtension_isAlgHom_iff (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ) :
    (∃ g : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L,
      g.toLinearMap = linearExtendOnGrassmann b (finExtGenMap b n φ₀ s)) ↔
      ∀ j : Fin n,
        φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1 := by
  rw [lemma_linear_trans_for_end hchar b (finExtGenMap b n φ₀ s)]
  refine ⟨fun hanti j ↦ ?_, fun hodd ↦ finExtGenMap_antiComm_of_odd b n φ₀ s hodd⟩
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  let i₁ : ℕ+ := Nat.succPNat j.1
  let k₀ : ℕ+ := Nat.succPNat n
  have hi₁ : (i₁ : ℕ) ≤ n := by
    change (Nat.succPNat j.1 : ℕ) ≤ n
    rw [Nat.succPNat_coe]
    exact Nat.succ_le_of_lt j.2
  have hk₀ : ¬ (k₀ : ℕ) ≤ n := by
    change ¬ (Nat.succPNat n : ℕ) ≤ n
    rw [Nat.succPNat_coe]
    omega
  have h12 := hanti i₁ k₀
  rw [finExtGenMap_of_le b n φ₀ s hi₁, finExtGenMap_of_gt b n φ₀ s hk₀,
    mul_smul_comm, smul_mul_assoc, ← smul_add] at h12
  have hs_ne : (s k₀ : F) ≠ 0 :=
    Units.ne_zero (Units.map (Int.castRingHom F).toMonoidHom (s k₀))
  have hanti_y :
      embedFinExterior b n (φ₀ (ExteriorAlgebra.ι F (Pi.single j 1))) * grassmannGen b k₀ +
        grassmannGen b k₀ *
          embedFinExterior b n (φ₀ (ExteriorAlgebra.ι F (Pi.single j 1))) = 0 := by
    rw [fin_ext_of_succPNat j] at h12
    exact (smul_eq_zero.mp h12).resolve_left hs_ne
  let y := φ₀ (ExteriorAlgebra.ι F (Pi.single j 1))
  let y₀ := Superalgebra.proj (canonicalGrassmannGrading F (Fin n → F)) 0 y
  let y₁ := Superalgebra.proj (canonicalGrassmannGrading F (Fin n → F)) 1 y
  have hy_split : y = y₀ + y₁ := (Superalgebra.proj_zero_add_proj_one _ y).symm
  have hy₀_mem : y₀ ∈ canonicalGrassmannGrading F (Fin n → F) 0 := Superalgebra.proj_mem _ 0 y
  have hy₁_mem : y₁ ∈ canonicalGrassmannGrading F (Fin n → F) 1 := Superalgebra.proj_mem _ 1 y
  have h1_anti : embedFinExterior b n y₁ * grassmannGen b k₀ +
      grassmannGen b k₀ * embedFinExterior b n y₁ = 0 :=
    embedFinExterior_odd_antiComm b n hy₁_mem hk₀
  have h0_anti : embedFinExterior b n y₀ * grassmannGen b k₀ +
      grassmannGen b k₀ * embedFinExterior b n y₀ = 0 := by
    have htot := hanti_y
    change embedFinExterior b n y * grassmannGen b k₀ +
      grassmannGen b k₀ * embedFinExterior b n y = 0 at htot
    rw [hy_split, map_add, add_mul, mul_add] at htot
    have hrearr :
        (embedFinExterior b n y₀ * grassmannGen b k₀ +
          grassmannGen b k₀ * embedFinExterior b n y₀) +
        (embedFinExterior b n y₁ * grassmannGen b k₀ +
          grassmannGen b k₀ * embedFinExterior b n y₁) = 0 := by
      calc
        _ = (embedFinExterior b n y₀ * grassmannGen b k₀ +
              embedFinExterior b n y₁ * grassmannGen b k₀) +
            (grassmannGen b k₀ * embedFinExterior b n y₀ +
              grassmannGen b k₀ * embedFinExterior b n y₁) := by abel
        _ = 0 := htot
    rwa [h1_anti, add_zero] at hrearr
  have h0_comm : embedFinExterior b n y₀ * grassmannGen b k₀ =
      grassmannGen b k₀ * embedFinExterior b n y₀ :=
    embedFinExterior_even_comm b n hy₀_mem hk₀
  rw [← h0_comm, ← two_smul F, smul_eq_zero] at h0_anti
  have hy₀_zero : y₀ = 0 :=
    embedFinExterior_mul_gt_eq_zero_imp b n (h0_anti.resolve_left htwo)
  have hy_eq : y = y₁ := by rw [hy_split, hy₀_zero, zero_add]
  change y ∈ canonicalGrassmannGrading F (Fin n → F) 1
  rwa [hy_eq]

private lemma finList_prod_mem_canonical {n : ℕ}
    (l : List (ExteriorAlgebra F (Fin n → F)))
    (hl : ∀ u ∈ l, u ∈ canonicalGrassmannGrading F (Fin n → F) 1) :
    (Even l.length → l.prod ∈ canonicalGrassmannGrading F (Fin n → F) 0) ∧
      (Odd l.length → l.prod ∈ canonicalGrassmannGrading F (Fin n → F) 1) := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ by simp only [List.prod_nil]; exact SetLike.one_mem_graded _,
      fun h ↦ absurd h (by simp)⟩
  | cons u tl ih =>
    have hu : u ∈ canonicalGrassmannGrading F (Fin n → F) 1 := hl u (by simp)
    have htl := ih fun v hv ↦ hl v (by simp [hv])
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have htl_odd : Odd tl.length := by
        obtain ⟨k, hk⟩ := hev
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      exact odd_mul_odd_mem_even hu (htl.2 htl_odd)
    · have htl_even : Even tl.length := by
        obtain ⟨k, hk⟩ := hodd
        simp only [List.length_cons] at hk
        exact ⟨k, by omega⟩
      exact odd_mul_even_mem_odd hu (htl.1 htl_even)

private lemma finAut_map_mem_canonical_of_odd {n : ℕ}
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (hodd : ∀ j : Fin n,
      φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1)
    (d : ZMod 2) {x : ExteriorAlgebra F (Fin n → F)}
    (hx : x ∈ canonicalGrassmannGrading F (Fin n → F) d) :
    φ₀ x ∈ canonicalGrassmannGrading F (Fin n → F) d := by
  have hd : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hd d with rfl | rfl
  · rw [canonicalGrassmannGrading_zero_eq_span (Pi.basisFun F (Fin n))] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht_even, rfl⟩ := hx
      rw [(Pi.basisFun F (Fin n)).exteriorAlgebra_eq_prod_map_sort, map_list_prod, List.map_map,
        List.map_map]
      refine (finList_prod_mem_canonical _ fun u hu ↦ ?_).1
        (by simpa [Finset.length_sort] using ht_even)
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      simpa [Function.comp_apply, Pi.basisFun_apply] using hodd j
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact (canonicalGrassmannGrading F (Fin n → F) 0).add_mem ih₁ ih₂
    | smul c x _ ih =>
      rw [map_smul]
      exact (canonicalGrassmannGrading F (Fin n → F) 0).smul_mem c ih
  · rw [canonicalGrassmannGrading_one_eq_span (Pi.basisFun F (Fin n))] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht_odd, rfl⟩ := hx
      rw [(Pi.basisFun F (Fin n)).exteriorAlgebra_eq_prod_map_sort, map_list_prod, List.map_map,
        List.map_map]
      refine (finList_prod_mem_canonical _ fun u hu ↦ ?_).2
        (by simpa [Finset.length_sort] using ht_odd)
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      simpa [Function.comp_apply, Pi.basisFun_apply] using hodd j
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact (canonicalGrassmannGrading F (Fin n → F) 1).add_mem ih₁ ih₂
    | smul c x _ ih =>
      rw [map_smul]
      exact (canonicalGrassmannGrading F (Fin n → F) 1).smul_mem c ih

private lemma finAut_symm_odd_of_odd {n : ℕ}
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (hodd : ∀ j : Fin n,
      φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1)
    (j : Fin n) :
    φ₀.symm (ExteriorAlgebra.ι F (Pi.single j 1)) ∈
      canonicalGrassmannGrading F (Fin n → F) 1 := by
  let 𝒜 := canonicalGrassmannGrading F (Fin n → F)
  let y : ExteriorAlgebra F (Fin n → F) := ExteriorAlgebra.ι F (Pi.single j 1)
  have hy_mem : y ∈ 𝒜 1 := by
    dsimp only [𝒜]
    rw [canonicalGrassmannGrading_one_eq_span (Pi.basisFun F (Fin n))]
    refine Submodule.subset_span ⟨{j}, by simp, ?_⟩
    rw [(Pi.basisFun F (Fin n)).exteriorAlgebra_eq_prod_map_sort, Finset.sort_singleton,
      List.map_singleton, List.map_singleton, List.prod_singleton, Pi.basisFun_apply]
  let x := φ₀.symm y
  let x₀ := Superalgebra.proj 𝒜 0 x
  let x₁ := Superalgebra.proj 𝒜 1 x
  have hx_split : x = x₀ + x₁ := (Superalgebra.proj_zero_add_proj_one 𝒜 x).symm
  have hφ₀_x₀ : φ₀ x₀ ∈ 𝒜 0 :=
    finAut_map_mem_canonical_of_odd φ₀ hodd 0 (Superalgebra.proj_mem 𝒜 0 x)
  have hφ₀_x₁ : φ₀ x₁ ∈ 𝒜 1 :=
    finAut_map_mem_canonical_of_odd φ₀ hodd 1 (Superalgebra.proj_mem 𝒜 1 x)
  have hφ₀_eq : φ₀ x₀ + φ₀ x₁ = y := by
    rw [← map_add, ← hx_split]
    exact φ₀.apply_symm_apply y
  have hφ₀_x₀_one : φ₀ x₀ ∈ 𝒜 1 := by
    have hsub : φ₀ x₀ = y - φ₀ x₁ := eq_sub_of_add_eq hφ₀_eq
    rw [hsub]
    exact (𝒜 1).sub_mem hy_mem hφ₀_x₁
  have hφ₀_x₀_bot : φ₀ x₀ ∈ 𝒜 0 ⊓ 𝒜 1 := ⟨hφ₀_x₀, hφ₀_x₀_one⟩
  rw [Superalgebra.inf_eq_bot 𝒜, Submodule.mem_bot] at hφ₀_x₀_bot
  have hx₀_zero : x₀ = 0 := φ₀.injective (hφ₀_x₀_bot.trans (map_zero φ₀).symm)
  have hx_eq : x = x₁ := by rw [hx_split, hx₀_zero, zero_add]
  change x ∈ 𝒜 1
  rw [hx_eq]
  exact Superalgebra.proj_mem 𝒜 1 x

private lemma finExtEnd_embedFinExterior (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (n : ℕ) (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ)
    (hodd : ∀ j : Fin n,
      φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1)
    (x : ExteriorAlgebra F (Fin n → F)) :
    endomorphismOfAntiComm hchar b (finExtGenMap b n φ₀ s)
        (finExtGenMap_antiComm_of_odd b n φ₀ s hodd) (embedFinExterior b n x) =
      embedFinExterior b n (φ₀ x) := by
  let g := endomorphismOfAntiComm hchar b (finExtGenMap b n φ₀ s)
    (finExtGenMap_antiComm_of_odd b n φ₀ s hodd)
  change (g.comp (embedFinExterior b n)) x = ((embedFinExterior b n).comp φ₀.toAlgHom) x
  congr 1
  refine ExteriorAlgebra.hom_ext_basis (Pi.basisFun F (Fin n)) fun j ↦ ?_
  have hjle : (Nat.succPNat j.1 : ℕ) ≤ n := by
    rw [Nat.succPNat_coe]
    exact Nat.succ_le_of_lt j.2
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Pi.basisFun_apply,
    embedFinExterior_ι_single, endomorphismOfAntiComm_grassmannGen,
    finExtGenMap_of_le b n φ₀ s hjle, fin_ext_of_succPNat j]

/-- **Remark 8 (Section 3.2, lines 472–489)**: over a field `F` with `ringChar F ≠ 2`, the sorted
linear extension `linearExtendOnGrassmann b (finExtGenMap b n φ₀ s)` extending a finite-dimensional
automorphism `φ₀` on $e_1, \dots, e_n$ by tail signs `s i ∈ ℤˣ` ($i > n$) defines an `F`-algebra
automorphism (`ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L`) if and only if
$\varphi_0(e_j) \in E_{(1)}$ for every $1 \le j \le n$. -/
theorem remark_finDimExtension_isAlgEquiv_iff (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ) :
    (∃ ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L,
      ψ.toLinearMap = linearExtendOnGrassmann b (finExtGenMap b n φ₀ s)) ↔
      ∀ j : Fin n,
        φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun hodd ↦ ?_⟩
  · exact (remark_finDimExtension_isAlgHom_iff hchar b n φ₀ s).mp ⟨ψ.toAlgHom, hψ⟩
  · have hodd_symm : ∀ j : Fin n,
        φ₀.symm (ExteriorAlgebra.ι F (Pi.single j 1)) ∈
          canonicalGrassmannGrading F (Fin n → F) 1 :=
      finAut_symm_odd_of_odd φ₀ hodd
    have hanti := finExtGenMap_antiComm_of_odd b n φ₀ s hodd
    have hanti_symm := finExtGenMap_antiComm_of_odd b n φ₀.symm s hodd_symm
    let g := endomorphismOfAntiComm hchar b (finExtGenMap b n φ₀ s) hanti
    let g' := endomorphismOfAntiComm hchar b (finExtGenMap b n φ₀.symm s) hanti_symm
    have hs2 : ∀ i : ℕ+, ((s i : ℤ) * (s i : ℤ)) = 1 := fun i ↦ by
      rcases Int.units_eq_one_or (s i) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hcomp_left : g'.comp g = AlgHom.id F (ExteriorAlgebra F L) := by
      refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
        endomorphismOfAntiComm_grassmannGen]
      by_cases hi : (i : ℕ) ≤ n
      · rw [finExtGenMap_of_le b n φ₀ s hi,
          finExtEnd_embedFinExterior hchar b n φ₀.symm s hodd_symm,
          φ₀.symm_apply_apply, embedFinExterior_ι_single, pnat_ext_of_sub_one i]
      · rw [finExtGenMap_of_gt b n φ₀ s hi, map_smul, endomorphismOfAntiComm_grassmannGen,
          finExtGenMap_of_gt b n φ₀.symm s hi, smul_smul, ← Int.cast_mul, hs2 i, Int.cast_one,
          one_smul]
    have hcomp_right : g.comp g' = AlgHom.id F (ExteriorAlgebra F L) := by
      refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
        endomorphismOfAntiComm_grassmannGen]
      by_cases hi : (i : ℕ) ≤ n
      · rw [finExtGenMap_of_le b n φ₀.symm s hi,
          finExtEnd_embedFinExterior hchar b n φ₀ s hodd,
          φ₀.apply_symm_apply, embedFinExterior_ι_single, pnat_ext_of_sub_one i]
      · rw [finExtGenMap_of_gt b n φ₀.symm s hi, map_smul, endomorphismOfAntiComm_grassmannGen,
          finExtGenMap_of_gt b n φ₀ s hi, smul_smul, ← Int.cast_mul, hs2 i, Int.cast_one,
          one_smul]
    refine ⟨AlgEquiv.ofAlgHom g g' hcomp_right hcomp_left, ?_⟩
    exact endomorphismOfAntiComm_toLinearMap hchar b (finExtGenMap b n φ₀ s) hanti

/-- **Remark 8 (Section 3.2, lines 486–487)**: when $\varphi_0(e_j) \in E_{(1)}$ for all
$1 \le j \le n$ and $\varphi_0^2 = \mathrm{id}$, the extended generator assignment
`finExtGenMap b n φ₀ s` defines an involutive `F`-algebra automorphism of `ExteriorAlgebra F L`. -/
theorem remark_finDimExtension_involutive (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (n : ℕ)
    (φ₀ : ExteriorAlgebra F (Fin n → F) ≃ₐ[F] ExteriorAlgebra F (Fin n → F))
    (s : ℕ+ → ℤˣ)
    (hodd : ∀ j : Fin n,
      φ₀ (ExteriorAlgebra.ι F (Pi.single j 1)) ∈ canonicalGrassmannGrading F (Fin n → F) 1)
    (hφ₀ : ∀ x, φ₀ (φ₀ x) = x) :
    ∃ ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L,
      (∀ x, ψ (ψ x) = x) ∧ ∀ i : ℕ+, ψ (grassmannGen b i) = finExtGenMap b n φ₀ s i := by
  have hanti := finExtGenMap_antiComm_of_odd b n φ₀ s hodd
  let g := endomorphismOfAntiComm hchar b (finExtGenMap b n φ₀ s) hanti
  have hinv : ∀ i : ℕ+, g (finExtGenMap b n φ₀ s i) = grassmannGen b i := by
    intro i
    by_cases hi : (i : ℕ) ≤ n
    · rw [finExtGenMap_of_le b n φ₀ s hi,
        finExtEnd_embedFinExterior hchar b n φ₀ s hodd,
        hφ₀, embedFinExterior_ι_single, pnat_ext_of_sub_one i]
    · rw [finExtGenMap_of_gt b n φ₀ s hi, map_smul, endomorphismOfAntiComm_grassmannGen,
        finExtGenMap_of_gt b n φ₀ s hi, smul_smul, ← Int.cast_mul]
      have hs2 : ((s i : ℤ) * (s i : ℤ)) = 1 := by
        rcases Int.units_eq_one_or (s i) with h1 | hm1
        · simp [h1]
        · simp [hm1]
      rw [hs2, Int.cast_one, one_smul]
  exact ⟨automorphismOfAntiCommInvolutive hchar b (finExtGenMap b n φ₀ s) hanti hinv,
    automorphismOfAntiCommInvolutive_involutive hchar b (finExtGenMap b n φ₀ s) hanti hinv,
    automorphismOfAntiCommInvolutive_grassmannGen hchar b (finExtGenMap b n φ₀ s) hanti hinv⟩

end Type2Remark

end Papers.arxiv_2508_15628
