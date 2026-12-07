module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.MOLS
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2510_01509.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Algebraic Upper Bound and Projective Plane Tightness for Complete-Graph XOR Multiproducts

This module formalizes the linear-algebraic upper bound over $\mathbb{F}_2$ for clique numbers of
XOR multiproducts of complete graphs and its projective-plane tightness construction from Füredi,
Imolay, and Schweitzer, *Clique number of xor-powers of Kneser graphs*
(`Furedi_Imolay_Schweitzer_kneser_xor_products.tex`, Sections 3.1
and 3.3), under standard Lean axioms:

1. **Complete-graph XOR multiproduct correspondence**: identifies
   $\prod^{\mathrm{xor}}_i KG(U_i, 1)$ with $\prod^{\mathrm{xor}}_i K_{U_i}$
   (`piXorProd_kneserGraph_one_iso_top`, `cliqueNum_piXorProd_top_eq`,
   `kneserXorCliqueNum_one_right_eq_top`).
2. **Characteristic vectors over $\mathbb{F}_2$ and unique odd linear dependency**: defines
   `setCharVec V X : ↥V → ZMod 2`, proves the scalar-product intersection identity, and proves that
   when $|\mathcal{S}|$ is odd, any non-trivial $\mathbb{F}_2$-linear dependency on
   $\{\vec{X} : X \in \mathcal{S} \cup \mathcal{A}\}$ is the unique all-ones sum.
3. **Algebraic upper bound**: proves $\omega(K_{n_1} \cdots K_{n_\ell}) \le |V| - \ell + 1$ for
   $\ell \ge 2$ and $n_i \ge 1$ via $\mathbb{F}_2$-dimension in both parity regimes of
   $|\mathcal{S}|$, deducing $f_\ell(n, 1) \le \ell n - \ell + 1$.
4. **Projective-plane tightness**: proves $f_\ell(\ell - 1, 1) = (\ell - 1)^2$ whenever $\ell$ is
   even and a finite projective plane of order $\ell - 1$ exists, specializes to odd prime powers
   $\ell - 1 = p^r$, and exhibits concrete witnesses $f_4(3, 1) = 9$ and $f_3(2, 1) = 2$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- **Complete-graph XOR isomorphism**: `piXorProd_kneserGraph_one_iso_top`,
  `piXorProd_kneserGraph_one_iso_top_apply`, `piXorProd_kneserGraph_one_iso_top_symm_apply`,
  `cliqueNum_piXorProd_top_eq`, `kneserXorCliqueNum_one_right_eq_top`.
- **Characteristic vectors and odd linear dependency**: `setCharVec`, `setCharVec_def`,
  `setCharVec_apply`, `setCharVec_empty`, `setCharVec_inj_on_subset`,
  `sum_setCharVec_mul_eq_card_inter`, `injective_of_pairwise_disjoint_card_pos`,
  `IsSemiIntersecting.disjoint_image_base`, `IsSemiIntersecting.card_inter_add_card_disjoint`,
  `IsSemiIntersecting.even_card_add_one_add_card_inter`,
  `eq_one_of_linear_dep_isSemiIntersecting_odd`, `eq_one_of_sum_setCharVec_eq_zero_of_odd`,
  `eq_on_union_of_sum_setCharVec_eq_zero_of_odd`.
- **Upper bounds**: `card_add_card_le_of_isSemiIntersecting_one`,
  `card_le_of_isSemiIntersecting_one`, `cliqueNum_piXorProd_top_le`,
  `cliqueNum_piXorProd_top_fintype_le`, `kneserXorCliqueNum_one_right_le`.
- **Projective-plane tightness**: `kneserXorCliqueNum_succ_eq_sq_of_existsFiniteProjectivePlane`,
  `kneserXorCliqueNum_eq_sq_of_existsFiniteProjectivePlane`, `kneserXorCliqueNum_prime_pow_eq_sq`,
  `kneserXorCliqueNum_four_three_one`, `kneserXorCliqueNum_three_two_one`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`:
- Section 3.1, Lemma 3.2 (`\label{lemma_1}`), `\eqref{eq1_v}`–`\eqref{eq1_T}`:
  `eq_one_of_linear_dep_isSemiIntersecting_odd`, `eq_one_of_sum_setCharVec_eq_zero_of_odd`,
  `eq_on_union_of_sum_setCharVec_eq_zero_of_odd`.
- Section 3.1, Theorem 3.1 (`\label{th_1_upper}`): `card_le_of_isSemiIntersecting_one`,
  `cliqueNum_piXorProd_top_le`, `cliqueNum_piXorProd_top_fintype_le`,
  `kneserXorCliqueNum_one_right_le`.
- Section 3.3 (`\label{ss_ell=1_remarks}`):
  `kneserXorCliqueNum_succ_eq_sq_of_existsFiniteProjectivePlane`,
  `kneserXorCliqueNum_eq_sq_of_existsFiniteProjectivePlane`, `kneserXorCliqueNum_prime_pow_eq_sq`,
  `kneserXorCliqueNum_four_three_one`, `kneserXorCliqueNum_three_two_one`.
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function SimpleGraph

/-! ### 1. Complete-Graph XOR Multiproduct Correspondence -/

/-- Canonical graph isomorphism identifying the `k = 1` Kneser XOR multiproduct with the XOR
multiproduct of complete graphs. -/
noncomputable def piXorProd_kneserGraph_one_iso_top {ι : Type*} [Finite ι] (U : ι → Type*) :
    (piXorProd fun i ↦ kneserGraph (U i) 1) ≃g piXorProd fun i ↦ (⊤ : SimpleGraph (U i)) :=
  Iso.piXorProdCongr fun i ↦ kneserGraphOneIsoTop (U i)

@[simp]
theorem piXorProd_kneserGraph_one_iso_top_apply {ι : Type*} [Finite ι] (U : ι → Type*)
    (x : ∀ i, {s : Finset (U i) // s.card = 1}) (i : ι) :
    piXorProd_kneserGraph_one_iso_top U x i = kneserGraphOneIsoTop (U i) (x i) := by rfl

@[simp]
theorem piXorProd_kneserGraph_one_iso_top_symm_apply {ι : Type*} [Finite ι] (U : ι → Type*)
    (y : ∀ i, U i) (i : ι) :
    (piXorProd_kneserGraph_one_iso_top U).symm y i = ⟨{y i}, Finset.card_singleton (y i)⟩ := by
  rfl

/-- The clique number of an XOR multiproduct of complete graphs equals that of the corresponding
`k = 1` Kneser XOR multiproduct. -/
theorem cliqueNum_piXorProd_top_eq {ι : Type*} [Finite ι] (U : ι → Type*) :
    (piXorProd fun i ↦ (⊤ : SimpleGraph (U i))).cliqueNum =
      (piXorProd fun i ↦ kneserGraph (U i) 1).cliqueNum :=
  (cliqueNum_eq_of_iso (piXorProd_kneserGraph_one_iso_top U)).symm

/-- At `k = 1`, `kneserXorCliqueNum ℓ n 1` equals the clique number of the `ℓ`-th XOR power of the
complete graph on `Fin n`. -/
theorem kneserXorCliqueNum_one_right_eq_top (ℓ n : ℕ) :
    kneserXorCliqueNum ℓ n 1 = ((⊤ : SimpleGraph (Fin n)).xorPow ℓ).cliqueNum := by
  rw [kneserXorCliqueNum_def]
  exact cliqueNum_eq_of_iso ((kneserGraphOneIsoTop (Fin n)).xorPowCongr ℓ)

/-! ### 2. Characteristic Vectors over `ZMod 2` and Unique Odd Linear Dependency -/

section ZModTwoLinearDependency

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hbb : b + b = 0 := by rw [← two_mul, h2, zero_mul]
  exact add_right_cancel (h.trans hbb.symm)

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma zmod2_natCast_eq_zero_of_even {m : ℕ} (hm : Even m) : (m : ZMod 2) = 0 := by
  obtain ⟨r, rfl⟩ := hm; have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [← two_mul, Nat.cast_mul, h2, zero_mul]

private lemma zmod2_natCast_eq_one_of_odd {m : ℕ} (hm : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨r, rfl⟩ := hm; have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, h2, zero_mul, zero_add]

/-- The characteristic vector in `↥V → ZMod 2` of a finite set `X` restricted to `V`. -/
def setCharVec {α : Type*} [DecidableEq α] (V X : Finset α) : ↥V → ZMod 2 :=
  fun v ↦ if v.1 ∈ X then 1 else 0

/-- Definitional unfolding of `setCharVec`. -/
theorem setCharVec_def {α : Type*} [DecidableEq α] (V X : Finset α) :
    setCharVec V X = fun v ↦ if v.1 ∈ X then 1 else 0 := by rfl

@[simp, grind =]
theorem setCharVec_apply {α : Type*} [DecidableEq α] (V X : Finset α) (v : ↥V) :
    setCharVec V X v = if v.1 ∈ X then 1 else 0 := by rfl

/-- The characteristic vector of the empty set is the zero vector in `↥V → ZMod 2`. -/
@[simp]
theorem setCharVec_empty {α : Type*} [DecidableEq α] (V : Finset α) :
    setCharVec V (∅ : Finset α) = 0 := by ext v; simp

/-- Subsets of `V` are uniquely determined by their characteristic vectors in `↥V → ZMod 2`. -/
theorem setCharVec_inj_on_subset {α : Type*} [DecidableEq α] {V X Y : Finset α}
    (hX : X ⊆ V) (hY : Y ⊆ V) (heq : setCharVec V X = setCharVec V Y) : X = Y := by
  ext a; by_cases haV : a ∈ V
  · have hv := congrFun heq ⟨a, haV⟩; simp only [setCharVec_apply] at hv
    by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;> simp_all
  · exact ⟨fun haX ↦ absurd (hX haX) haV, fun haY ↦ absurd (hY haY) haV⟩

/-- The standard scalar product of characteristic vectors in `↥V → ZMod 2` counts `|X ∩ Y|`
modulo `2` whenever `Y ⊆ V`. -/
theorem sum_setCharVec_mul_eq_card_inter {α : Type*} [DecidableEq α] {V X Y : Finset α}
    (hY : Y ⊆ V) :
    ∑ v : ↥V, setCharVec V X v * setCharVec V Y v = ((X ∩ Y).card : ZMod 2) := by
  have hmul (v : ↥V) :
      setCharVec V X v * setCharVec V Y v = if v.1 ∈ X ∩ Y then (1 : ZMod 2) else 0 := by
    simp only [setCharVec_apply, mem_inter]
    by_cases hx : v.1 ∈ X <;> by_cases hy : v.1 ∈ Y <;> simp [hx, hy]
  simp_rw [hmul, Finset.sum_boole]; congr 1
  refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun a ha ↦
      ⟨⟨a, hY (Finset.mem_inter.mp ha).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

/-- Pairwise disjoint nonempty base sets are distinct. -/
theorem injective_of_pairwise_disjoint_card_pos {ι α : Type*} {A : ι → Finset α}
    (hdisj : Pairwise (Disjoint on A)) (hpos : ∀ i, 1 ≤ (A i).card) : Function.Injective A := by
  intro i j hij; by_contra hne
  have hd : Disjoint (A i) (A j) := hdisj hne
  rw [← hij, disjoint_self] at hd
  have hc : (A i).card = 0 := by simp [hd]
  have hp := hpos i; omega

/-- When `2 ≤ Fintype.card ι`, no member of a `1`-semi-intersecting family `𝒮` coincides with any
base set `A i`. -/
theorem IsSemiIntersecting.disjoint_image_base {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (hι : 2 ≤ Fintype.card ι)
    (h𝒮 : IsSemiIntersecting A 1 𝒮) : Disjoint 𝒮 (Finset.univ.image A) := by
  classical
  refine Finset.disjoint_left.mpr fun S hS hSA ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hSA
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  have hcard1 : (A i ∩ A j).card = 1 := h𝒮.card_inter_eq hS j
  rw [Finset.disjoint_iff_inter_eq_empty.mp (h𝒮.pairwise_disjoint hij.symm),
    Finset.card_empty] at hcard1
  exact Nat.zero_ne_one hcard1

/-- For any two members `S, T` of an `ι`-semi-intersecting family with `k = 1`, `|S ∩ T|` plus the
number of base sets on which `S` and `T` are disjoint equals `Fintype.card ι`. -/
theorem IsSemiIntersecting.card_inter_add_card_disjoint {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A 1 𝒮)
    {S T : Finset α} (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) :
    (S ∩ T).card + (Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i)).card =
      Fintype.card ι := by
  have hbi : Finset.univ.biUnion (fun i ↦ (S ∩ T) ∩ A i) = S ∩ T := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun ⟨hxS, hxT⟩ ↦ ?_⟩
    obtain ⟨i, -, hxA⟩ := mem_biUnion.mp (h𝒮.subset_biUnion hS hxS)
    exact ⟨i, ⟨hxS, hxT⟩, hxA⟩
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) fun i ↦ (S ∩ T) ∩ A i :=
    fun i _ j _ hij ↦ (h𝒮.pairwise_disjoint hij).mono inter_subset_right inter_subset_right
  have hcard_inter : (S ∩ T).card = ∑ i : ι, ((S ∩ T) ∩ A i).card :=
    (congrArg Finset.card hbi).symm.trans (card_biUnion hpw)
  have hterm (i : ι) :
      ((S ∩ T) ∩ A i).card + (if Disjoint (S ∩ A i) (T ∩ A i) then 1 else 0) = 1 := by
    have heq_inter : (S ∩ T) ∩ A i = (S ∩ A i) ∩ (T ∩ A i) := by
      ext x; simp only [mem_inter]; tauto
    rw [heq_inter]
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (h𝒮.card_inter_eq hS i)
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (h𝒮.card_inter_eq hT i)
    rw [hs, ht]
    split_ifs with hd
    · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, zero_add]
    · have hst : s = t := by by_contra hne; exact hd (Finset.disjoint_singleton.mpr hne)
      subst hst; simp
  rw [hcard_inter, Finset.card_filter, ← Finset.sum_add_distrib]
  simpa using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i

/-- Distinct members `S ≠ T` of a `1`-semi-intersecting family satisfy
`Even (Fintype.card ι + 1 + (S ∩ T).card)`. -/
theorem IsSemiIntersecting.even_card_add_one_add_card_inter {ι α : Type*} [Fintype ι]
    [DecidableEq α] {A : ι → Finset α} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A 1 𝒮)
    {S T : Finset α} (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (hST : S ≠ T) :
    Even (Fintype.card ι + 1 + (S ∩ T).card) := by
  obtain ⟨r, hr⟩ := h𝒮.odd_card_disjoint hS hT hST
  have hsum := h𝒮.card_inter_add_card_disjoint hS hT
  exact ⟨(S ∩ T).card + r + 1, by omega⟩

/-- Indexed form of the unique odd linear dependency over `ZMod 2`: if `𝒮` is a
`1`-semi-intersecting family of odd cardinality on nonempty pairwise disjoint base sets
`A : ι → Finset α` with `1 ≤ Fintype.card ι`, then every non-trivial `ZMod 2`-linear dependency
among the characteristic vectors of `𝒮` and `A` has all coefficients equal to `1`. -/
theorem eq_one_of_linear_dep_isSemiIntersecting_odd {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (hι : 1 ≤ Fintype.card ι)
    (hA : ∀ i, 1 ≤ (A i).card) (h𝒮 : IsSemiIntersecting A 1 𝒮) (hodd : Odd 𝒮.card)
    {αS : ↥𝒮 → ZMod 2} {αA : ι → ZMod 2} (hne : (∃ S, αS S ≠ 0) ∨ (∃ i, αA i ≠ 0))
    (hsum : (∑ S : ↥𝒮, αS S • setCharVec (Finset.univ.biUnion A) S.1) +
      (∑ i : ι, αA i • setCharVec (Finset.univ.biUnion A) (A i)) = 0) :
    (∀ S, αS S = 1) ∧ (∀ i, αA i = 1) := by
  classical
  let V := Finset.univ.biUnion A
  have hdot (Y : Finset α) (hY : Y ⊆ V) :
      (∑ S : ↥𝒮, αS S * ((S.1 ∩ Y).card : ZMod 2)) +
        (∑ j : ι, αA j * ((A j ∩ Y).card : ZMod 2)) = 0 := by
    calc
      (∑ S : ↥𝒮, αS S * ((S.1 ∩ Y).card : ZMod 2)) +
          (∑ j : ι, αA j * ((A j ∩ Y).card : ZMod 2))
        = (∑ S : ↥𝒮, ∑ v : ↥V, αS S * (setCharVec V S.1 v * setCharVec V Y v)) +
            (∑ j : ι, ∑ v : ↥V, αA j * (setCharVec V (A j) v * setCharVec V Y v)) := by
          congr 1
          · refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.mul_sum, sum_setCharVec_mul_eq_card_inter hY]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, sum_setCharVec_mul_eq_card_inter hY]
      _ = ∑ v : ↥V, ((∑ S : ↥𝒮, αS S • setCharVec V S.1) +
            (∑ j : ι, αA j • setCharVec V (A j))) v * setCharVec V Y v := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset ↥𝒮)),
            Finset.sum_comm (s := (Finset.univ : Finset ι)), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hsum]; simp
  have heq_v (i : ι) (v : α) (hv : v ∈ A i) :
      (∑ S : ↥𝒮, αS S * if v ∈ S.1 then 1 else 0) + αA i = 0 := by
    have hd := hdot {v}
      (Finset.singleton_subset_iff.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
    have h1 (S : ↥𝒮) : ((S.1 ∩ {v}).card : ZMod 2) = if v ∈ S.1 then 1 else 0 := by
      by_cases hvs : v ∈ S.1 <;> simp [hvs]
    have h2 (j : ι) : αA j * ((A j ∩ {v}).card : ZMod 2) = if j = i then αA i else 0 := by
      by_cases hji : j = i
      · subst hji; simp [hv]
      · simp [hji, Finset.disjoint_right.mp (h𝒮.pairwise_disjoint hji) hv]
    simp_rw [h1, h2] at hd
    simpa using hd
  have heq_Ai (i : ι) : (∑ S : ↥𝒮, αS S) + αA i * ((A i).card : ZMod 2) = 0 := by
    have hd := hdot (A i) (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))
    have h1 (S : ↥𝒮) : αS S * ((S.1 ∩ A i).card : ZMod 2) = αS S := by
      rw [h𝒮.card_inter_eq S.2 i, Nat.cast_one, mul_one]
    have h2 (j : ι) : αA j * ((A j ∩ A i).card : ZMod 2) =
        if j = i then αA i * ((A i).card : ZMod 2) else 0 := by
      by_cases hji : j = i
      · subst hji; simp
      · rw [Finset.disjoint_iff_inter_eq_empty.mp (h𝒮.pairwise_disjoint hji)]; simp [hji]
    simp_rw [h1, h2] at hd
    simpa using hd
  have heq_T (T : ↥𝒮) :
      (∑ S : ↥𝒮, ((S.1 ∩ T.1).card : ZMod 2) * αS S) + (∑ j : ι, αA j) = 0 := by
    have hd := hdot T.1 (h𝒮.subset_biUnion T.2)
    have h1 (S : ↥𝒮) :
        αS S * ((S.1 ∩ T.1).card : ZMod 2) = ((S.1 ∩ T.1).card : ZMod 2) * αS S := mul_comm _ _
    have h2 (j : ι) : αA j * ((A j ∩ T.1).card : ZMod 2) = αA j := by
      rw [Finset.inter_comm, h𝒮.card_inter_eq T.2 j, Nat.cast_one, mul_one]
    simp_rw [h1, h2] at hd
    exact hd
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hι
  let ℓ := Fintype.card ι
  let C : ZMod 2 := ((ℓ + 1 : ℕ) : ZMod 2) * (αA i₀ * ((A i₀).card : ZMod 2)) + ∑ j : ι, αA j
  have hαS_eq_C (T : ↥𝒮) : αS T = C := by
    have hcomb : ((ℓ + 1 : ℕ) : ZMod 2) * ((∑ S : ↥𝒮, αS S) + αA i₀ * ((A i₀).card : ZMod 2)) +
        ((∑ S : ↥𝒮, ((S.1 ∩ T.1).card : ZMod 2) * αS S) + (∑ j : ι, αA j)) = 0 := by
      rw [heq_Ai i₀, heq_T T, mul_zero, add_zero]
    have hlhs : ((ℓ + 1 : ℕ) : ZMod 2) * ((∑ S : ↥𝒮, αS S) + αA i₀ * ((A i₀).card : ZMod 2)) +
        ((∑ S : ↥𝒮, ((S.1 ∩ T.1).card : ZMod 2) * αS S) + (∑ j : ι, αA j)) =
        (∑ S : ↥𝒮, ((ℓ + 1 + (S.1 ∩ T.1).card : ℕ) : ZMod 2) * αS S) + C := by
      simp only [C, mul_add, Finset.mul_sum, Nat.cast_add]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hlhs] at hcomb
    have hcoeff (S : ↥𝒮) :
        ((ℓ + 1 + (S.1 ∩ T.1).card : ℕ) : ZMod 2) * αS S = if S = T then αS T else 0 := by
      split_ifs with hST
      · subst hST
        have hc : (S.1 ∩ S.1).card = ℓ := by rw [Finset.inter_self, h𝒮.card_eq S.2, mul_one]
        rw [zmod2_natCast_eq_one_of_odd ⟨ℓ, by omega⟩, one_mul]
      · have heven_off := h𝒮.even_card_add_one_add_card_inter S.2 T.2 (fun h ↦ hST (Subtype.ext h))
        rw [zmod2_natCast_eq_zero_of_even heven_off, zero_mul]
    simp_rw [hcoeff] at hcomb
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcomb
    exact zmod2_eq_of_add_eq_zero hcomb
  have hC_ne : C ≠ 0 := by
    intro hC0
    have hS0 (S : ↥𝒮) : αS S = 0 := (hαS_eq_C S).trans hC0
    have hA0 (i : ι) : αA i = 0 := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hA i)
      simpa [hS0] using heq_v i v hv
    exact hne.elim (fun ⟨S, hS⟩ ↦ hS (hS0 S)) (fun ⟨i, hi⟩ ↦ hi (hA0 i))
  have hS1 (S : ↥𝒮) : αS S = 1 := (hαS_eq_C S).trans (zmod2_eq_one_of_ne_zero hC_ne)
  refine ⟨hS1, fun i ↦ ?_⟩
  have hAi := heq_Ai i
  have hsumS : (∑ S : ↥𝒮, αS S) = 1 := by
    simp only [hS1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact zmod2_natCast_eq_one_of_odd hodd
  rw [hsumS] at hAi
  have hprod : αA i * ((A i).card : ZMod 2) = 1 := (zmod2_eq_of_add_eq_zero hAi).symm
  exact zmod2_eq_one_of_ne_zero fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hprod)

/-- Union-family form of the unique odd linear dependency over `ZMod 2`: when `2 ≤ Fintype.card ι`,
`∀ i, 1 ≤ (A i).card`, `IsSemiIntersecting A 1 𝒮`, and `Odd 𝒮.card`, every non-trivial
`ZMod 2`-linear dependency on `𝒮 ∪ Finset.univ.image A` assigns coefficient `1` to every member. -/
theorem eq_one_of_sum_setCharVec_eq_zero_of_odd {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (hι : 2 ≤ Fintype.card ι)
    (hA : ∀ i, 1 ≤ (A i).card) (h𝒮 : IsSemiIntersecting A 1 𝒮) (hodd : Odd 𝒮.card)
    {c : Finset α → ZMod 2} (hne : ∃ X ∈ 𝒮 ∪ Finset.univ.image A, c X ≠ 0)
    (hsum : ∑ X ∈ 𝒮 ∪ Finset.univ.image A,
      c X • setCharVec (Finset.univ.biUnion A) X = 0) :
    ∀ X ∈ 𝒮 ∪ Finset.univ.image A, c X = 1 := by
  classical
  have hinj := injective_of_pairwise_disjoint_card_pos h𝒮.pairwise_disjoint hA
  rw [Finset.sum_union (h𝒮.disjoint_image_base hι), ← Finset.sum_attach (s := 𝒮),
    Finset.sum_image (fun i _ j _ hij ↦ hinj hij)] at hsum
  have hne' : (∃ S : ↥𝒮, c S.1 ≠ 0) ∨ (∃ i : ι, c (A i) ≠ 0) := by
    obtain ⟨X, hX, hcX⟩ := hne
    rcases Finset.mem_union.mp hX with hXS | hXA
    · exact Or.inl ⟨⟨X, hXS⟩, hcX⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hXA; exact Or.inr ⟨i, hcX⟩
  have ⟨hS1, hA1⟩ :=
    eq_one_of_linear_dep_isSemiIntersecting_odd (by omega) hA h𝒮 hodd hne' hsum
  intro X hX
  rcases Finset.mem_union.mp hX with hXS | hXA
  · exact hS1 ⟨X, hXS⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hXA; exact hA1 i

/-- Uniqueness of non-trivial `ZMod 2`-linear dependencies on `𝒮 ∪ Finset.univ.image A` when
`𝒮.card` is odd: any two non-trivial dependencies coincide on `𝒮 ∪ Finset.univ.image A`. -/
theorem eq_on_union_of_sum_setCharVec_eq_zero_of_odd {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (hι : 2 ≤ Fintype.card ι)
    (hA : ∀ i, 1 ≤ (A i).card) (h𝒮 : IsSemiIntersecting A 1 𝒮) (hodd : Odd 𝒮.card)
    {c₁ c₂ : Finset α → ZMod 2} (hne₁ : ∃ X ∈ 𝒮 ∪ Finset.univ.image A, c₁ X ≠ 0)
    (hsum₁ : ∑ X ∈ 𝒮 ∪ Finset.univ.image A, c₁ X • setCharVec (Finset.univ.biUnion A) X = 0)
    (hne₂ : ∃ X ∈ 𝒮 ∪ Finset.univ.image A, c₂ X ≠ 0)
    (hsum₂ : ∑ X ∈ 𝒮 ∪ Finset.univ.image A, c₂ X • setCharVec (Finset.univ.biUnion A) X = 0) :
    ∀ X ∈ 𝒮 ∪ Finset.univ.image A, c₁ X = c₂ X := fun X hX ↦
  (eq_one_of_sum_setCharVec_eq_zero_of_odd hι hA h𝒮 hodd hne₁ hsum₁ X hX).trans
    (eq_one_of_sum_setCharVec_eq_zero_of_odd hι hA h𝒮 hodd hne₂ hsum₂ X hX).symm

end ZModTwoLinearDependency

/-! ### 3. Algebraic Upper Bound for Complete-Graph XOR Multiproducts -/

section UpperBound

private noncomputable def charCombLinearMap {α : Type*} [DecidableEq α] (V : Finset α)
    (ℱ : Finset (Finset α)) : (↥ℱ → ZMod 2) →ₗ[ZMod 2] (↥V → ZMod 2) where
  toFun c := ∑ X : ↥ℱ, c X • setCharVec V X.1
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

private lemma card_le_add_one_of_ker_sub_span_one {α : Type*} [DecidableEq α] (V : Finset α)
    (ℱ : Finset (Finset α))
    (hker : ∀ c : ↥ℱ → ZMod 2, (∃ X, c X ≠ 0) →
      ∑ X : ↥ℱ, c X • setCharVec V X.1 = 0 → ∀ X, c X = 1) : ℱ.card ≤ V.card + 1 := by
  let f := charCombLinearMap V ℱ
  have hker_le : LinearMap.ker f ≤ Submodule.span (ZMod 2) {(fun _ : ↥ℱ ↦ (1 : ZMod 2))} := by
    intro c hc; rw [LinearMap.mem_ker] at hc
    by_cases h0 : ∃ X, c X ≠ 0
    · have hc1 : c = (1 : ZMod 2) • (fun _ : ↥ℱ ↦ (1 : ZMod 2)) := by
        ext X; simp [hker c h0 hc X]
      exact hc1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · push Not at h0; exact (funext h0 : c = 0) ▸ Submodule.zero_mem _
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker f) ≤ 1 :=
    (Submodule.finrank_mono hker_le).trans <| by
      simpa using finrank_span_le_card ({(fun _ : ↥ℱ ↦ (1 : ZMod 2))} : Set (↥ℱ → ZMod 2))
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range f) ≤ V.card := by
    simpa [Module.finrank_pi (ZMod 2), Fintype.card_coe] using
      Submodule.finrank_le (LinearMap.range f)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_pi (ZMod 2), Fintype.card_coe ℱ] at hrn; omega

private lemma card_le_of_ker_eq_bot {α : Type*} [DecidableEq α] (V : Finset α)
    (ℱ : Finset (Finset α))
    (hker : ∀ c : ↥ℱ → ZMod 2, ∑ X : ↥ℱ, c X • setCharVec V X.1 = 0 → ∀ X, c X = 0) :
    ℱ.card ≤ V.card := by
  let f := charCombLinearMap V ℱ
  have hker_bot : LinearMap.ker f = ⊥ := by
    ext c; simp only [LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun hc ↦ funext (hker c hc), fun hc ↦ by subst hc; simp⟩
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range f) ≤ V.card := by
    simpa [Module.finrank_pi (ZMod 2), Fintype.card_coe] using
      Submodule.finrank_le (LinearMap.range f)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker_bot, finrank_bot, add_zero, Module.finrank_pi (ZMod 2), Fintype.card_coe ℱ] at hrn
  omega

/-- Additive form of the complete-graph semi-intersecting upper bound: for `2 ≤ Fintype.card ι`
and `∀ i, 1 ≤ (A i).card`, every `1`-semi-intersecting family `𝒮` satisfies
`𝒮.card + Fintype.card ι ≤ (Finset.univ.biUnion A).card + 1`. -/
theorem card_add_card_le_of_isSemiIntersecting_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (hι : 2 ≤ Fintype.card ι)
    (hA : ∀ i, 1 ≤ (A i).card) (h𝒮 : IsSemiIntersecting A 1 𝒮) :
    𝒮.card + Fintype.card ι ≤ (Finset.univ.biUnion A).card + 1 := by
  classical
  let V := Finset.univ.biUnion A
  change 𝒮.card + Fintype.card ι ≤ V.card + 1
  let 𝒜 := Finset.univ.image A
  have hinj := injective_of_pairwise_disjoint_card_pos h𝒮.pairwise_disjoint hA
  have hcard𝒜 : 𝒜.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hV_ge : Fintype.card ι ≤ V.card := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) A :=
      fun i _ j _ hij ↦ h𝒮.pairwise_disjoint hij
    simpa [V, Finset.card_biUnion hpw] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hA i
  have sub_dep_all_one {𝒯 : Finset (Finset α)} (h𝒯 : IsSemiIntersecting A 1 𝒯)
      (hodd𝒯 : Odd 𝒯.card) (c : ↥(𝒯 ∪ 𝒜) → ZMod 2) (hne : ∃ X, c X ≠ 0)
      (hsum : ∑ X : ↥(𝒯 ∪ 𝒜), c X • setCharVec V X.1 = 0) : ∀ X : ↥(𝒯 ∪ 𝒜), c X = 1 := by
    let c' : Finset α → ZMod 2 := fun X ↦ if hX : X ∈ 𝒯 ∪ 𝒜 then c ⟨X, hX⟩ else 0
    have hc' (X : ↥(𝒯 ∪ 𝒜)) : c' X.1 = c X := by simp only [c', X.2, dite_true]
    have hsum' : ∑ X ∈ 𝒯 ∪ 𝒜, c' X • setCharVec V X = 0 := by
      rw [← Finset.sum_attach (s := 𝒯 ∪ 𝒜)]; simp_rw [hc']; exact hsum
    obtain ⟨X₀, hX₀⟩ := hne
    have hall := eq_one_of_sum_setCharVec_eq_zero_of_odd hι hA h𝒯 hodd𝒯
      ⟨X₀.1, X₀.2, by rwa [hc' X₀]⟩ hsum'
    exact fun X ↦ (hc' X).symm.trans (hall X.1 X.2)
  rcases Nat.even_or_odd 𝒮.card with ⟨r, hr⟩ | hodd
  · by_cases h0 : 𝒮.card = 0
    · omega
    · obtain ⟨T₁, hT₁, T₂, hT₂, hT12⟩ := Finset.one_lt_card.mp (by omega : 1 < 𝒮.card)
      let 𝒮₁ := 𝒮.erase T₁; let 𝒮₂ := 𝒮.erase T₂
      have h𝒮₁ : IsSemiIntersecting A 1 𝒮₁ := h𝒮.mono (Finset.erase_subset T₁ 𝒮)
      have h𝒮₂ : IsSemiIntersecting A 1 𝒮₂ := h𝒮.mono (Finset.erase_subset T₂ 𝒮)
      have hcard₁ : 𝒮₁.card = 𝒮.card - 1 := Finset.card_erase_of_mem hT₁
      have hcard₂ : 𝒮₂.card = 𝒮.card - 1 := Finset.card_erase_of_mem hT₂
      have hodd₁ : Odd 𝒮₁.card := ⟨r - 1, by omega⟩
      have hodd₂ : Odd 𝒮₂.card := by rw [hcard₂, ← hcard₁]; exact hodd₁
      have hcardU₁ : (𝒮₁ ∪ 𝒜).card = 𝒮.card - 1 + Fintype.card ι := by
        rw [Finset.card_union_of_disjoint (h𝒮₁.disjoint_image_base hι), hcard₁, hcard𝒜]
      have hcardU₂ : (𝒮₂ ∪ 𝒜).card = 𝒮.card - 1 + Fintype.card ι := by
        rw [Finset.card_union_of_disjoint (h𝒮₂.disjoint_image_base hι), hcard₂, hcard𝒜]
      by_cases hdep₁ : ∃ c : ↥(𝒮₁ ∪ 𝒜) → ZMod 2,
          (∃ X, c X ≠ 0) ∧ ∑ X : ↥(𝒮₁ ∪ 𝒜), c X • setCharVec V X.1 = 0
      · by_cases hdep₂ : ∃ c : ↥(𝒮₂ ∪ 𝒜) → ZMod 2,
            (∃ X, c X ≠ 0) ∧ ∑ X : ↥(𝒮₂ ∪ 𝒜), c X • setCharVec V X.1 = 0
        · exfalso
          obtain ⟨c₁, hne₁, hsum₁⟩ := hdep₁; obtain ⟨c₂, hne₂, hsum₂⟩ := hdep₂
          have hall₁ := sub_dep_all_one h𝒮₁ hodd₁ c₁ hne₁ hsum₁
          have hall₂ := sub_dep_all_one h𝒮₂ hodd₂ c₂ hne₂ hsum₂
          have hones₁ : ∑ X ∈ 𝒮₁ ∪ 𝒜, setCharVec V X = 0 := by
            rw [← Finset.sum_attach (s := 𝒮₁ ∪ 𝒜)]; simpa [hall₁] using hsum₁
          have hones₂ : ∑ X ∈ 𝒮₂ ∪ 𝒜, setCharVec V X = 0 := by
            rw [← Finset.sum_attach (s := 𝒮₂ ∪ 𝒜)]; simpa [hall₂] using hsum₂
          have hdisj𝒮 := h𝒮.disjoint_image_base hι
          have herase {T : Finset α} (hT : T ∈ 𝒮) : 𝒮.erase T ∪ 𝒜 = (𝒮 ∪ 𝒜).erase T := by
            have hTnotA : T ∉ 𝒜 := Finset.disjoint_left.mp hdisj𝒮 hT
            ext X; simp only [mem_union, mem_erase]
            exact ⟨fun h ↦ h.elim (fun ⟨hne, hS⟩ ↦ ⟨hne, Or.inl hS⟩)
              (fun hA' ↦ ⟨fun heq ↦ hTnotA (heq ▸ hA'), Or.inr hA'⟩),
              fun ⟨hne, h⟩ ↦ h.elim (fun hS ↦ Or.inl ⟨hne, hS⟩) Or.inr⟩
          have hfull₁ : ∑ X ∈ 𝒮 ∪ 𝒜, setCharVec V X = setCharVec V T₁ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_union_left 𝒜 hT₁), ← herase hT₁, hones₁,
              add_zero]
          have hfull₂ : ∑ X ∈ 𝒮 ∪ 𝒜, setCharVec V X = setCharVec V T₂ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_union_left 𝒜 hT₂), ← herase hT₂, hones₂,
              add_zero]
          exact hT12 (setCharVec_inj_on_subset (h𝒮.subset_biUnion hT₁) (h𝒮.subset_biUnion hT₂)
            (hfull₁.symm.trans hfull₂))
        · push Not at hdep₂
          have hle := card_le_of_ker_eq_bot V (𝒮₂ ∪ 𝒜) fun c hsum X ↦ by
            by_contra hneX; exact hdep₂ c ⟨X, hneX⟩ hsum
          rw [hcardU₂] at hle; omega
      · push Not at hdep₁
        have hle := card_le_of_ker_eq_bot V (𝒮₁ ∪ 𝒜) fun c hsum X ↦ by
          by_contra hneX; exact hdep₁ c ⟨X, hneX⟩ hsum
        rw [hcardU₁] at hle; omega
  · have hcardU : (𝒮 ∪ 𝒜).card = 𝒮.card + Fintype.card ι := by
      rw [Finset.card_union_of_disjoint (h𝒮.disjoint_image_base hι), hcard𝒜]
    have hle := card_le_add_one_of_ker_sub_span_one V (𝒮 ∪ 𝒜) (sub_dep_all_one h𝒮 hodd)
    rw [hcardU] at hle; omega

/-- For `2 ≤ Fintype.card ι` and `∀ i, 1 ≤ (A i).card`, every `1`-semi-intersecting family `𝒮`
satisfies `𝒮.card ≤ (Finset.univ.biUnion A).card - Fintype.card ι + 1`. -/
theorem card_le_of_isSemiIntersecting_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {𝒮 : Finset (Finset α)} (hι : 2 ≤ Fintype.card ι)
    (hA : ∀ i, 1 ≤ (A i).card) (h𝒮 : IsSemiIntersecting A 1 𝒮) :
    𝒮.card ≤ (Finset.univ.biUnion A).card - Fintype.card ι + 1 := by
  have hadd := card_add_card_le_of_isSemiIntersecting_one hι hA h𝒮
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) A :=
    fun i _ j _ hij ↦ h𝒮.pairwise_disjoint hij
  have hV_ge : Fintype.card ι ≤ (Finset.univ.biUnion A).card := by
    simpa [Finset.card_biUnion hpw] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hA i
  omega

/-- Algebraic upper bound for the clique number of the XOR multiproduct of complete graphs
`K_{n_1}, ..., K_{n_ℓ}`: when `2 ≤ Fintype.card ι` and `∀ i, 1 ≤ n i`,
`ω(∏^{xor}_i K_{n_i}) ≤ (∑ i, n i) - Fintype.card ι + 1`. -/
theorem cliqueNum_piXorProd_top_le {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (hι : 2 ≤ Fintype.card ι) (hn : ∀ i, 1 ≤ n i) :
    (piXorProd fun i ↦ (⊤ : SimpleGraph (Fin (n i)))).cliqueNum ≤
      (∑ i, n i) - Fintype.card ι + 1 := by
  classical
  rw [cliqueNum_piXorProd_top_eq]
  obtain ⟨𝒮, h𝒮, hcard𝒮⟩ := exists_isSemiIntersecting_card_eq_piXorProd_cliqueNum n 1
  rw [← hcard𝒮]
  let A : ι → Finset (Σ i, Fin (n i)) :=
    fun i ↦ Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩
  have hA_card (i : ι) : (A i).card = n i := by simp [A]
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) A :=
    fun i _ j _ hij ↦ h𝒮.pairwise_disjoint hij
  have hV_card : (Finset.univ.biUnion A).card = ∑ i, n i := by
    rw [Finset.card_biUnion hpw]; exact Finset.sum_congr rfl fun i _ ↦ hA_card i
  rw [← hV_card]
  exact card_le_of_isSemiIntersecting_one hι (fun i ↦ (hA_card i).symm ▸ hn i) h𝒮

/-- Algebraic upper bound for the clique number of the XOR multiproduct of complete graphs on
arbitrary nonempty finite vertex types `V : ι → Type*`. -/
theorem cliqueNum_piXorProd_top_fintype_le {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (hι : 2 ≤ Fintype.card ι) :
    (piXorProd fun i ↦ (⊤ : SimpleGraph (V i))).cliqueNum ≤
      (∑ i, Fintype.card (V i)) - Fintype.card ι + 1 := by
  have hiso : (piXorProd fun i ↦ (⊤ : SimpleGraph (V i))) ≃g
      piXorProd fun i ↦ (⊤ : SimpleGraph (Fin (Fintype.card (V i)))) :=
    Iso.piXorProdCongr fun i ↦ { toEquiv := Fintype.equivFin (V i), map_rel_iff' := by simp }
  rw [cliqueNum_eq_of_iso hiso]
  exact cliqueNum_piXorProd_top_le hι fun _ ↦ Fintype.card_pos

/-- Upper bound for `f_ℓ(n, 1)`: for `2 ≤ ℓ` and `1 ≤ n`,
`kneserXorCliqueNum ℓ n 1 ≤ ℓ * n - ℓ + 1`. -/
theorem kneserXorCliqueNum_one_right_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) :
    kneserXorCliqueNum ℓ n 1 ≤ ℓ * n - ℓ + 1 := by
  rw [kneserXorCliqueNum_one_right_eq_top, xorPow_def]
  simpa using cliqueNum_piXorProd_top_le (ι := Fin ℓ) (n := fun _ ↦ n) (by simpa using hℓ)
    (fun _ ↦ hn)

end UpperBound

/-! ### 4. Projective-Plane Tightness and Concrete Witnesses -/

section ProjectivePlaneTightness

/-- If `q` is odd and a finite projective plane of order `q` exists, then
`kneserXorCliqueNum (q + 1) q 1 = q ^ 2`, attaining `(q + 1) * q - (q + 1) + 1 = q ^ 2`. -/
theorem kneserXorCliqueNum_succ_eq_sq_of_existsFiniteProjectivePlane {q : ℕ} (hq : Odd q)
    (hplane : Configuration.ExistsFiniteProjectivePlane q) :
    kneserXorCliqueNum (q + 1) q 1 = q ^ 2 := by
  classical
  obtain ⟨P, L, _, _, _, _, hord⟩ := Configuration.existsFiniteProjectivePlane_iff.mp hplane
  have : Fintype P := Fintype.ofFinite P; have : Fintype L := Fintype.ofFinite L
  have h1lt : 1 < q := hord ▸ Configuration.ProjectivePlane.one_lt_order P L
  have hupper : kneserXorCliqueNum (q + 1) q 1 ≤ q ^ 2 := by
    have hle := kneserXorCliqueNum_one_right_le (ℓ := q + 1) (n := q) (by omega) (by omega)
    have harith : (q + 1) * q - (q + 1) + 1 = q ^ 2 := by
      have hsub : q + 1 ≤ (q + 1) * q := by nlinarith
      zify [hsub]; ring
    rwa [harith] at hle
  obtain ⟨v, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  let ι := {l : L // v ∈ l}
  have hcard_ι : Fintype.card ι = q + 1 := by
    have hlc := Configuration.ProjectivePlane.lineCount_eq (P := P) L v
    rwa [Configuration.lineCount, Nat.card_eq_fintype_card, hord] at hlc
  let pts (l : L) : Finset P := Finset.univ.filter (· ∈ l)
  have hpts_card (l : L) : (pts l).card = q + 1 := by
    have hpc := Configuration.ProjectivePlane.pointCount_eq P l
    rwa [Configuration.pointCount, Nat.card_eq_fintype_card, hord,
      Fintype.card_subtype (· ∈ l)] at hpc
  let A (i : ι) : Finset P := (pts i.1).erase v
  have hA_card (i : ι) : (A i).card = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, i.2⟩), hpts_card i.1]
    omega
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦
    Finset.disjoint_left.mpr fun p hpi hpj ↦
      (Configuration.Nondegenerate.eq_or_eq (Finset.mem_filter.mp (Finset.mem_erase.mp hpi).2).2
        i.2 (Finset.mem_filter.mp (Finset.mem_erase.mp hpj).2).2 j.2).elim
        (Finset.mem_erase.mp hpi).1 (fun heq ↦ hij (Subtype.ext heq))
  let nonInc : Finset L := Finset.univ.filter (fun l : L ↦ v ∉ l)
  have hnonInc_card : nonInc.card = q ^ 2 := by
    have htot : (Finset.univ.filter (fun l : L ↦ v ∈ l)).card + nonInc.card = Fintype.card L :=
      (Finset.card_filter_add_card_filter_not (fun l : L ↦ v ∈ l)).trans Finset.card_univ
    have hinc : (Finset.univ.filter (fun l : L ↦ v ∈ l)).card = q + 1 := by
      rw [← Fintype.card_subtype (fun l : L ↦ v ∈ l)]; exact hcard_ι
    have hL : Fintype.card L = q ^ 2 + q + 1 := by
      simpa [hord] using Configuration.ProjectivePlane.card_lines P L
    omega
  have hpts_inj : Function.Injective pts := by
    intro l₁ l₂ heq; by_contra hne
    obtain ⟨p₀, -, hp₀_uniq⟩ := Configuration.HasPoints.existsUnique_point P L l₁ l₂ hne
    have hle1 : (pts l₁).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
      (hp₀_uniq x ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp (heq ▸ hx)).2⟩).trans
        (hp₀_uniq y ⟨(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp (heq ▸ hy)).2⟩).symm
    have hcard1 := hpts_card l₁; omega
  let 𝒮 : Finset (Finset P) := nonInc.image pts
  have h𝒮_card : 𝒮.card = q ^ 2 := by
    rw [Finset.card_image_of_injective _ hpts_inj, hnonInc_card]
  have h𝒮_semi : IsSemiIntersecting A 1 𝒮 := by
    rw [isSemiIntersecting_iff]
    refine ⟨hA_disj, ?_, ?_⟩
    · intro S hS
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hS
      have hvl : v ∉ l := (Finset.mem_filter.mp hl).2
      refine ⟨fun p hp ↦ ?_, fun i ↦ ?_⟩
      · have hpl : p ∈ l := (Finset.mem_filter.mp hp).2
        have hpv : p ≠ v := fun heq ↦ hvl (heq ▸ hpl)
        have hax := Configuration.HasLines.mkLine_ax (L := L) hpv
        refine Finset.mem_biUnion.mpr ⟨⟨Configuration.HasLines.mkLine (L := L) hpv, hax.2⟩,
          Finset.mem_univ _, ?_⟩
        exact Finset.mem_erase.mpr ⟨hpv, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hax.1⟩⟩
      · obtain ⟨p₀, ⟨hp₀l, hp₀i⟩, hp₀_uniq⟩ :=
          Configuration.HasPoints.existsUnique_point P L l i.1 (fun heq ↦ hvl (heq ▸ i.2))
        have heq_sng : pts l ∩ A i = {p₀} := by
          ext p
          simp only [pts, A, mem_inter, mem_filter, mem_univ, true_and, mem_erase, mem_singleton]
          exact ⟨fun ⟨hpl, _, hpi⟩ ↦ hp₀_uniq p ⟨hpl, hpi⟩,
            by rintro rfl; exact ⟨hp₀l, fun heq ↦ hvl (heq ▸ hp₀l), hp₀i⟩⟩
        rw [heq_sng, Finset.card_singleton]
    · intro S₁ hS₁ S₂ hS₂ hneS
      obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp hS₂
      have hvl₁ : v ∉ l₁ := (Finset.mem_filter.mp hl₁).2
      obtain ⟨p₀, ⟨hp₀1, hp₀2⟩, hp₀_uniq⟩ :=
        Configuration.HasPoints.existsUnique_point P L l₁ l₂ (fun heq ↦ hneS (congrArg pts heq))
      have hp₀v : p₀ ≠ v := fun heq ↦ hvl₁ (heq ▸ hp₀1)
      obtain ⟨l₀, ⟨hp₀l₀, hvl₀⟩, hl₀_uniq⟩ :=
        Configuration.HasLines.existsUnique_line P L p₀ v hp₀v
      let i₀ : ι := ⟨l₀, hvl₀⟩
      have hfilter_eq :
          (Finset.univ.filter fun i : ι ↦ Disjoint (pts l₁ ∩ A i) (pts l₂ ∩ A i)) =
            (Finset.univ : Finset ι).erase i₀ := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
        refine ⟨fun hdisj hi ↦ ?_, fun hnei ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hnei ?_⟩
        · subst hi
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀1⟩,
              Finset.mem_erase.mpr ⟨hp₀v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀l₀⟩⟩⟩)
            (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀2⟩,
              Finset.mem_erase.mpr ⟨hp₀v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀l₀⟩⟩⟩)
        · have hp_l1 : p ∈ l₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp1).1).2
          have hp_l2 : p ∈ l₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp2).1).2
          have hp_i : p ∈ i.1 :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hp1).2).2).2
          have hpeq : p = p₀ := hp₀_uniq p ⟨hp_l1, hp_l2⟩
          subst hpeq; exact Subtype.ext (hl₀_uniq i.1 ⟨hp_i, i.2⟩)
      rw [hfilter_eq, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard_ι,
        Nat.add_sub_cancel]
      exact hq
  exact le_antisymm hupper (h𝒮_card ▸
    card_le_kneserXorCliqueNum_of_isSemiIntersecting h𝒮_semi hcard_ι hA_card)

/-- If `ℓ` is even and a finite projective plane of order `ℓ - 1` exists, then
`kneserXorCliqueNum ℓ (ℓ - 1) 1 = (ℓ - 1) ^ 2`. -/
theorem kneserXorCliqueNum_eq_sq_of_existsFiniteProjectivePlane {ℓ : ℕ} (heven : Even ℓ)
    (hplane : Configuration.ExistsFiniteProjectivePlane (ℓ - 1)) :
    kneserXorCliqueNum ℓ (ℓ - 1) 1 = (ℓ - 1) ^ 2 := by
  have h2 : 2 ≤ ℓ - 1 := by
    by_contra hlt
    exact Configuration.not_existsFiniteProjectivePlane_of_lt_two (Nat.lt_of_not_ge hlt) hplane
  obtain ⟨r, hr⟩ := heven
  have hsucc : (ℓ - 1) + 1 = ℓ := by omega
  simpa [hsucc] using
    kneserXorCliqueNum_succ_eq_sq_of_existsFiniteProjectivePlane ⟨r - 1, by omega⟩ hplane

/-- For every odd prime `p` and positive exponent `1 ≤ r`,
`kneserXorCliqueNum (p ^ r + 1) (p ^ r) 1 = (p ^ r) ^ 2`. -/
theorem kneserXorCliqueNum_prime_pow_eq_sq {p r : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hr : 1 ≤ r) : kneserXorCliqueNum (p ^ r + 1) (p ^ r) 1 = (p ^ r) ^ 2 :=
  kneserXorCliqueNum_succ_eq_sq_of_existsFiniteProjectivePlane hp_odd.pow
    (Configuration.existsFiniteProjectivePlane_of_prime_pow hp (by omega))

/-- Concrete tightness witness at `p = 3, r = 1` (`ℓ = 4, n = 3`): `f_4(3, 1) = 9`, attaining
`4 * 3 - 4 + 1 = 9`. -/
theorem kneserXorCliqueNum_four_three_one : kneserXorCliqueNum 4 3 1 = 9 := by
  simpa using kneserXorCliqueNum_prime_pow_eq_sq (p := 3) (r := 1) (by decide) (by decide) le_rfl

/-- Concrete sharpness witness showing that `Even ℓ` is essential in the projective-plane
tightness construction: at `ℓ = 3`, a finite projective plane of order `ℓ - 1 = 2` exists (the
Fano plane), yet `f_3(2, 1) = 2 < 4 = (3 - 1) ^ 2`. -/
theorem kneserXorCliqueNum_three_two_one :
    Configuration.ExistsFiniteProjectivePlane (3 - 1) ∧ kneserXorCliqueNum 3 2 1 = 2 := by
  refine ⟨Configuration.existsFiniteProjectivePlane_two, le_antisymm ?_ ?_⟩
  · rw [kneserXorCliqueNum_one_right_eq_top]
    obtain ⟨C, hC⟩ := ((⊤ : SimpleGraph (Fin 2)).xorPow 3).exists_isNClique_cliqueNum
    rw [← hC.card_eq]
    have hnot_adj : ∀ x y : Fin 3 → Fin 2,
        x 0 + x 1 + x 2 = y 0 + y 1 + y 2 → ¬ ((⊤ : SimpleGraph (Fin 2)).xorPow 3).Adj x y := by
      decide
    let parity : (Fin 3 → Fin 2) → Fin 2 := fun x ↦ x 0 + x 1 + x 2
    have hpar_inj : Set.InjOn parity (C : Set (Fin 3 → Fin 2)) := fun x hx y hy hpar ↦ by
      by_contra hxy; exact hnot_adj x y hpar (hC.isClique hx hy hxy)
    calc
      C.card = (C.image parity).card := (Finset.card_image_of_injOn hpar_inj).symm
      _ ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
      _ = 2 := by decide
  · calc
      2 = kneserXorCliqueNum 2 2 1 := (kneserXorCliqueNum_two_one 2).symm
      _ ≤ kneserXorCliqueNum 3 2 1 := kneserXorCliqueNum_mono_left_of_pos (by omega) (by omega)

end ProjectivePlaneTightness

end Papers.arxiv_2510_01509
