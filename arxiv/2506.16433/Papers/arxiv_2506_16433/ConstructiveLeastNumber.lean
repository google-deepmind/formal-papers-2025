module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Coinductive
   well-foundedness", arXiv:2506.16433 (v2), https://arxiv.org/abs/2506.16433v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16433.CoinductiveNat

/-!
# The Constructive Least Number Principle (`\mathrm{CLNP}`)

This module formalizes Section 5 (`\label{sec: CLNP}`, `Constructive_LNP2.tex:1520-1610`) of
Iosif Petrakis, *Coinductive well-foundedness* (`arXiv:2506.16433v2`), under standard Lean
axioms: downset-located complemented subsets of `ℕ`, constructive and Brouwerian examples,
stability of downset locatedness under `<`-preserving preimages onto `B^1`, least elements of
complemented subsets and their minimal-logic properties, the constructive least number principle
`\mathrm{CLNP}` proved from `\exists\mathrm{WF}_{\mathbb{N}}`, the constructive equivalence
`\mathrm{LNP} \Leftrightarrow \mathrm{PEM}_{\mathbb{N}}` via `\mathrm{CLNP}`, and the direct proof
of prime divisibility via `\mathrm{CLNP}`.

## Main declarations

- `ComplementedSubsetNat.IsDownsetLocated`, `ComplementedSubsetNat.IsTotal.isDownsetLocated`,
  `isDownsetLocated_of_excludedMiddleNat`.
- `twoThreeSubset`, `strongEmptyNat_subset_twoThreeSubset_zero`,
  `twoThreeSubset_isDownsetLocated`, `twoThreeSubset_not_isTotal`,
  `pem_of_pemSubset_isDownsetLocated`, `excludedMiddleNat_of_forall_pemSubset_isDownsetLocated`.
- `ComplementedSubsetNat.IsDownsetLocated.comap`,
  `ComplementedSubsetNat.image_downset_comap_subset`,
  `ComplementedSubsetNat.preimage_downset_subset_downset_comap`.
- `ComplementedSubsetNat.IsLeastElem`, `ComplementedSubsetNat.IsTotal.isLeastElem_iff_negNat`,
  `ComplementedSubsetNat.IsLeastElem.le_of_mem_one`,
  `ComplementedSubsetNat.IsLeastElem.unique`,
  `ComplementedSubsetNat.isLeastElem_zero_of_mem_one`.
- `clnp_of_pos`, `clnp`, `leastNumberPrinciple_of_excludedMiddleNat`,
  `leastNumberPrinciple_iff_excludedMiddleNat`, `primeCompSubset`,
  `primeCompSubset_isDownsetLocated`, `exists_prime_dvd_via_clnp`.

## Source correspondence

- `\label{def: mcs}` (`Constructive_LNP2.tex:1525-1528`):
  `ComplementedSubsetNat.IsDownsetLocated`.
- `\label{ex: lpl}` (`Constructive_LNP2.tex:1530-1537`):
  `ComplementedSubsetNat.IsTotal.isDownsetLocated`, `isDownsetLocated_of_excludedMiddleNat`,
  `twoThreeSubset`, `strongEmptyNat_subset_twoThreeSubset_zero`,
  `twoThreeSubset_downset_two_eq_strongEmptyNat`, `twoThreeSubset_isDownsetLocated`,
  `twoThreeSubset_not_isTotal`, `pem_of_pemSubset_isDownsetLocated`,
  `excludedMiddleNat_of_forall_pemSubset_isDownsetLocated`.
- `\label{prp: invlpc}` (`Constructive_LNP2.tex:1543-1560`):
  `ComplementedSubsetNat.IsDownsetLocated.comap`,
  `ComplementedSubsetNat.image_downset_comap_subset`,
  `ComplementedSubsetNat.preimage_downset_subset_downset_comap`,
  `ComplementedSubsetNat.preimage_downset_subset_downset_comap_of_monotone`.
- `\label{def: min}` (`Constructive_LNP2.tex:1569-1572`, incl. Footnote 4):
  `ComplementedSubsetNat.IsLeastElem`, `ComplementedSubsetNat.isLeastElem_iff_downset_subset`,
  `ComplementedSubsetNat.IsTotal.isLeastElem_iff_negNat`.
- `\label{cor: min1}` (`Constructive_LNP2.tex:1574-1588`):
  `ComplementedSubsetNat.IsLeastElem.le_of_mem_one`,
  `ComplementedSubsetNat.IsLeastElem.unique`,
  `ComplementedSubsetNat.isLeastElem_zero_of_mem_one`.
- `\label{thm: CLNP}` (`Constructive_LNP2.tex:1592-1606`, `1162-1163`):
  `ComplementedSubsetNat.IsLeastElem.isDownsetLocated`, `clnp_of_pos`, `clnp`,
  `empty_isDownsetLocated_and_not_exists_isLeastElem`,
  `leastNumberPrinciple_of_excludedMiddleNat`, `leastNumberPrinciple_iff_excludedMiddleNat`.
- `Constructive_LNP2.tex:1606-1610`: `primeCompSubsetOne`, `primeCompSubsetZero`,
  `primeCompSubset`, `primeCompSubset_isDownsetLocated`, `exists_prime_dvd_via_clnp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16433

/-! ### 1. Downset-located complemented subsets of `ℕ` and examples -/

namespace ComplementedSubsetNat

/-- A complemented subset `A` of `ℕ` is downset located if for every `x₁ ∈ A.one`, either
`A.downset x₁ ⊆ A.zero` or `OverlapNat (A.downset x₁) A.one`. -/
def IsDownsetLocated (A : ComplementedSubsetNat) : Prop :=
  ∀ ⦃x₁ : ℕ⦄, x₁ ∈ A.one → A.downset x₁ ⊆ A.zero ∨ OverlapNat (A.downset x₁) A.one

lemma isDownsetLocated_def (A : ComplementedSubsetNat) :
    A.IsDownsetLocated =
      ∀ ⦃x₁ : ℕ⦄, x₁ ∈ A.one → A.downset x₁ ⊆ A.zero ∨ OverlapNat (A.downset x₁) A.one := by
  rfl

@[simp]
lemma isDownsetLocated_iff (A : ComplementedSubsetNat) :
    A.IsDownsetLocated ↔
      ∀ ⦃x₁ : ℕ⦄, x₁ ∈ A.one → A.downset x₁ ⊆ A.zero ∨ OverlapNat (A.downset x₁) A.one := by
  rfl

private lemma total_forall_lt_mem_zero_or_exists_lt_mem_one {A : ComplementedSubsetNat}
    (hA : A.IsTotal) (n : ℕ) :
    (∀ i : ℕ, i < n → i ∈ A.zero) ∨ (∃ i : ℕ, i < n ∧ i ∈ A.one) := by
  induction n with
  | zero => exact Or.inl fun _ hi ↦ nomatch hi
  | succ k ih =>
    rcases ih with hall0 | ⟨i, hik, hi1⟩
    · rcases hA.mem_one_or_mem_zero k with hk1 | hk0
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hk1⟩
      · refine Or.inl fun i hi ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · exact hall0 i hik
        · exact hk0
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hi1⟩

/-- Every total complemented subset of `ℕ` is constructively downset located. -/
theorem IsTotal.isDownsetLocated {A : ComplementedSubsetNat} (hA : A.IsTotal) :
    A.IsDownsetLocated := by
  rw [isDownsetLocated_iff]
  intro x₁ _
  rcases total_forall_lt_mem_zero_or_exists_lt_mem_one hA x₁ with hall0 | ⟨i, hix₁, hi1⟩
  · exact Or.inl fun y hy ↦ hall0 y ((A.mem_downset x₁ y).mp hy).2
  · exact Or.inr ((overlapNat_iff_exists _ _).mpr
      ⟨i, (A.mem_downset x₁ i).mpr ⟨(A.mem_dom i).mpr (Or.inl hi1), hix₁⟩, i, hi1, rfl⟩)

end ComplementedSubsetNat

private lemma dom_lt_mem_zero_or_exists_lt_mem_one_of_pem (hPEM : ExcludedMiddleNat)
    (A : ComplementedSubsetNat) (n : ℕ) :
    (∀ i : ℕ, i ∈ A.dom → i < n → i ∈ A.zero) ∨ (∃ i : ℕ, i < n ∧ i ∈ A.one) := by
  rw [excludedMiddleNat_def] at hPEM
  induction n with
  | zero => exact Or.inl fun _ _ hi ↦ nomatch hi
  | succ k ih =>
    rcases ih with hall0 | ⟨i, hik, hi1⟩
    · rcases hPEM (k ∈ A.one) with hk1 | hnk1
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hk1⟩
      · refine Or.inl fun i hi_dom hi_lt ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hik | rfl
        · exact hall0 i hi_dom hik
        · rcases (A.mem_dom i).mp hi_dom with hi1 | hi0
          · rw [negNat_def] at hnk1
            exact False.elim ((topNat_iff.mp peano₁) (botNat_iff.mp (hnk1 hi1)))
          · exact hi0
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hi1⟩

/-- Under `\mathrm{PEM}_{\mathbb{N}}`, every complemented subset of `ℕ` is downset located. -/
theorem isDownsetLocated_of_excludedMiddleNat (hPEM : ExcludedMiddleNat)
    (A : ComplementedSubsetNat) : A.IsDownsetLocated := by
  rw [ComplementedSubsetNat.isDownsetLocated_iff]
  intro x₁ _
  rcases dom_lt_mem_zero_or_exists_lt_mem_one_of_pem hPEM A x₁ with hall0 | ⟨i, hix₁, hi1⟩
  · refine Or.inl fun y hy ↦ ?_
    rcases (A.mem_downset x₁ y).mp hy with ⟨hy_dom, hy_lt⟩
    exact hall0 y hy_dom hy_lt
  · exact Or.inr ((overlapNat_iff_exists _ _).mpr
      ⟨i, (A.mem_downset x₁ i).mpr ⟨(A.mem_dom i).mpr (Or.inl hi1), hix₁⟩, i, hi1, rfl⟩)

/-- The non-total complemented subset `({2}, {3})` of `ℕ`. -/
def twoThreeSubset : ComplementedSubsetNat where
  one := {2}
  zero := {3}
  disj' := (stronglyDisjointNat_iff {2} {3}).mpr fun _ hx _ hy ↦
    hx.symm ▸ hy.symm ▸ (by decide : (2 : ℕ) ≠ 3)

@[simp]
lemma twoThreeSubset_one : twoThreeSubset.one = {2} := by rfl

@[simp]
lemma twoThreeSubset_zero : twoThreeSubset.zero = {3} := by rfl

/-- Minimal-logic proof of `strongEmptyNat ⊆ twoThreeSubset.zero`: from `x ≠ x`,
`(\mathrm{Ineq}_1)` gives `botNat`, whence `3 = 0 = x` without *ex falso quodlibet*. -/
theorem strongEmptyNat_subset_twoThreeSubset_zero :
    strongEmptyNat ⊆ twoThreeSubset.zero := by
  intro x hx
  rw [mem_strongEmptyNat_iff] at hx
  rw [twoThreeSubset_zero]
  have hb : botNat := nat_ineq₁ rfl hx
  exact (botNat_imp_zero_eq hb x).symm.trans (botNat_imp_zero_eq hb 3)

/-- Minimal-logic identification `twoThreeSubset.downset 2 = strongEmptyNat`. -/
theorem twoThreeSubset_downset_two_eq_strongEmptyNat :
    twoThreeSubset.downset 2 = strongEmptyNat := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · rw [ComplementedSubsetNat.mem_downset, ComplementedSubsetNat.mem_dom,
      twoThreeSubset_one, twoThreeSubset_zero] at hy
    rw [mem_strongEmptyNat_iff]
    rcases hy with ⟨hy2 | hy3, hylt⟩
    · exact nat_ne_of_lt (hy2 ▸ hylt)
    · have h23 : (2 : ℕ) ≤ 3 := Nat.le_succ 2
      exact nat_ne_of_lt (lt_of_lt_of_le hylt (hy3.symm ▸ h23))
  · have hx3 : x ∈ twoThreeSubset.zero := strongEmptyNat_subset_twoThreeSubset_zero hx
    rw [mem_strongEmptyNat_iff] at hx
    have hb : botNat := nat_ineq₁ rfl hx
    have hx0 : 0 = x := botNat_imp_zero_eq hb x
    rw [ComplementedSubsetNat.mem_downset]
    exact ⟨(twoThreeSubset.mem_dom x).mpr (Or.inr hx3), hx0 ▸ Nat.zero_lt_two⟩

/-- Minimal-logic proof that `twoThreeSubset` is downset located. -/
theorem twoThreeSubset_isDownsetLocated : twoThreeSubset.IsDownsetLocated := by
  rw [ComplementedSubsetNat.isDownsetLocated_iff]
  intro x₁ hx₁
  rw [twoThreeSubset_one] at hx₁
  refine Or.inl ?_
  rw [hx₁, twoThreeSubset_downset_two_eq_strongEmptyNat]
  exact strongEmptyNat_subset_twoThreeSubset_zero

/-- `twoThreeSubset` is not total (`0 ∉ twoThreeSubset.dom`). -/
theorem twoThreeSubset_not_isTotal : ¬ twoThreeSubset.IsTotal := by
  intro htot
  have h0 : (0 : ℕ) ∈ twoThreeSubset.dom := htot.mem_dom 0
  rw [ComplementedSubsetNat.mem_dom, twoThreeSubset_one, twoThreeSubset_zero] at h0
  rcases h0 with h02 | h03
  · exact absurd h02 (by decide)
  · exact absurd h03 (by decide)

/-- Minimal-logic Brouwerian reduction: if `pemSubset P` is downset located, then `P ∨ negNat P`
holds. -/
theorem pem_of_pemSubset_isDownsetLocated {P : Prop}
    (h : (pemSubset P).IsDownsetLocated) : P ∨ negNat P := by
  rw [ComplementedSubsetNat.isDownsetLocated_iff] at h
  have h1 : (1 : ℕ) ∈ (pemSubset P).one := by
    rw [pemSubset_one, pemSubsetOne_eq]
    exact Or.inl rfl
  rcases h h1 with hsub | hov
  · refine Or.inr ((negNat_def P).symm ▸ fun hP ↦ ?_)
    have h0_one : (0 : ℕ) ∈ (pemSubset P).one := by
      rw [pemSubset_one, pemSubsetOne_eq]
      exact Or.inr ⟨rfl, hP⟩
    have h0_down : (0 : ℕ) ∈ (pemSubset P).downset 1 :=
      ((pemSubset P).mem_downset 1 0).mpr
        ⟨((pemSubset P).mem_dom 0).mpr (Or.inl h0_one), Nat.zero_lt_one⟩
    have h0_zero : (0 : ℕ) ∈ (pemSubset P).zero := hsub h0_down
    exact nat_ineq₁ rfl ((pemSubset P).disj h0_one h0_zero)
  · rcases (overlapNat_iff_exists _ _).mp hov with ⟨x, hx_down, y, hy_one, hxy⟩
    have hy_lt : y < 1 := hxy ▸ (((pemSubset P).mem_downset 1 x).mp hx_down).2
    rw [pemSubset_one, pemSubsetOne_eq] at hy_one
    rcases hy_one with hy1 | ⟨_, hP⟩
    · have hb : botNat := nat_ineq₁ rfl (nat_ne_of_lt (hy1 ▸ hy_lt))
      exact Or.inr ((negNat_def P).symm ▸ fun _ ↦ hb)
    · exact Or.inl hP

/-- If `pemSubset P` is downset located for every `P : Prop`, then `\mathrm{PEM}_{\mathbb{N}}`
holds. -/
theorem excludedMiddleNat_of_forall_pemSubset_isDownsetLocated
    (h : ∀ P : Prop, (pemSubset P).IsDownsetLocated) : ExcludedMiddleNat := by
  rw [excludedMiddleNat_def]
  exact fun P ↦ pem_of_pemSubset_isDownsetLocated (h P)

/-! ### 2. Preimages of downset-located complemented subsets along monotone maps -/

namespace ComplementedSubsetNat

/-- Stability of downset locatedness under preimages along a `<`-preserving function `f : ℕ → ℕ`
whose range contains `B.one`. -/
theorem IsDownsetLocated.comap {f : ℕ → ℕ} {B : ComplementedSubsetNat} (hf : StrictMono f)
    (hB : B.IsDownsetLocated) (honto : B.one ⊆ Set.range f) :
    (B.comap f).IsDownsetLocated := by
  rw [isDownsetLocated_iff] at hB ⊢
  intro x₁ hx₁
  rw [comap_one] at hx₁
  rcases hB hx₁ with hsub | hov
  · refine Or.inl fun w hw ↦ ?_
    rcases ((B.comap f).mem_downset x₁ w).mp hw with ⟨hw_dom, hwx₁⟩
    rw [comap_dom] at hw_dom
    rw [comap_zero]
    exact hsub ((B.mem_downset (f x₁) (f w)).mpr ⟨hw_dom, hf hwx₁⟩)
  · rcases (overlapNat_iff_exists _ _).mp hov with ⟨u, hu_down, u₁, hu₁_one, huu₁⟩
    have hu₁_lt : u₁ < f x₁ := huu₁ ▸ ((B.mem_downset (f x₁) u).mp hu_down).2
    rcases honto hu₁_one with ⟨w, hfw⟩
    have hw_one : w ∈ (B.comap f).one := by
      rw [comap_one, Set.mem_preimage]
      exact hfw.symm ▸ hu₁_one
    have hw_lt : w < x₁ :=
      (isStronglyMonotone_iff f).mp (isStronglyMonotone_of_strictMono hf) (hfw.symm ▸ hu₁_lt)
    exact Or.inr ((overlapNat_iff_exists _ _).mpr
      ⟨w, ((B.comap f).mem_downset x₁ w).mpr ⟨((B.comap f).mem_dom w).mpr (Or.inl hw_one), hw_lt⟩,
        w, hw_one, rfl⟩)

/-- For `<`-preserving `f : ℕ → ℕ`, `f '' ((B.comap f).downset x) ⊆ B.downset (f x)`. -/
theorem image_downset_comap_subset {f : ℕ → ℕ} (hf : StrictMono f)
    (B : ComplementedSubsetNat) (x : ℕ) :
    f '' ((B.comap f).downset x) ⊆ B.downset (f x) := by
  rintro _ ⟨w, hw, rfl⟩
  rcases ((B.comap f).mem_downset x w).mp hw with ⟨hw_dom, hwx⟩
  rw [comap_dom] at hw_dom
  exact (B.mem_downset (f x) (f w)).mpr ⟨hw_dom, hf hwx⟩

/-- For strongly monotone `f : ℕ → ℕ`, `f ⁻¹' (B.downset (f x)) ⊆ (B.comap f).downset x`. -/
theorem preimage_downset_subset_downset_comap_of_isStronglyMonotone {f : ℕ → ℕ}
    (hf : IsStronglyMonotone f) (B : ComplementedSubsetNat) (x : ℕ) :
    f ⁻¹' (B.downset (f x)) ⊆ (B.comap f).downset x := by
  intro w hw
  rcases (B.mem_downset (f x) (f w)).mp hw with ⟨hfw_dom, hfw_lt⟩
  exact ((B.comap f).mem_downset x w).mpr
    ⟨(B.comap_dom f).symm ▸ hfw_dom, (isStronglyMonotone_iff f).mp hf hfw_lt⟩

/-- For `≤`-monotone `f : ℕ → ℕ`, `f ⁻¹' (B.downset (f x)) ⊆ (B.comap f).downset x`. -/
theorem preimage_downset_subset_downset_comap_of_monotone {f : ℕ → ℕ} (hf : Monotone f)
    (B : ComplementedSubsetNat) (x : ℕ) :
    f ⁻¹' (B.downset (f x)) ⊆ (B.comap f).downset x :=
  preimage_downset_subset_downset_comap_of_isStronglyMonotone
    (isStronglyMonotone_of_monotone hf) B x

/-- For `<`-preserving `f : ℕ → ℕ`, `f ⁻¹' (B.downset (f x)) ⊆ (B.comap f).downset x`. -/
theorem preimage_downset_subset_downset_comap {f : ℕ → ℕ} (hf : StrictMono f)
    (B : ComplementedSubsetNat) (x : ℕ) :
    f ⁻¹' (B.downset (f x)) ⊆ (B.comap f).downset x :=
  preimage_downset_subset_downset_comap_of_isStronglyMonotone
    (isStronglyMonotone_of_strictMono hf) B x

/-! ### 3. Least elements of complemented subsets of `ℕ` -/

/-- A natural number `μ` is a least element of a complemented subset `A` of `ℕ` if `μ ∈ A.one`
and every `x ∈ A.dom` with `x < μ` belongs to `A.zero`. -/
def IsLeastElem (A : ComplementedSubsetNat) (μ : ℕ) : Prop :=
  μ ∈ A.one ∧ ∀ ⦃x : ℕ⦄, x ∈ A.dom → x < μ → x ∈ A.zero

lemma isLeastElem_def (A : ComplementedSubsetNat) (μ : ℕ) :
    A.IsLeastElem μ = (μ ∈ A.one ∧ ∀ ⦃x : ℕ⦄, x ∈ A.dom → x < μ → x ∈ A.zero) := by rfl

@[simp]
lemma isLeastElem_iff (A : ComplementedSubsetNat) (μ : ℕ) :
    A.IsLeastElem μ ↔ μ ∈ A.one ∧ ∀ ⦃x : ℕ⦄, x ∈ A.dom → x < μ → x ∈ A.zero := by rfl

/-- Reformulation of `A.IsLeastElem μ` as `μ ∈ A.one ∧ A.downset μ ⊆ A.zero`. -/
lemma isLeastElem_iff_downset_subset (A : ComplementedSubsetNat) (μ : ℕ) :
    A.IsLeastElem μ ↔ μ ∈ A.one ∧ A.downset μ ⊆ A.zero := by
  rw [isLeastElem_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx_dom hx_lt ↦ ?_⟩
  · rcases (A.mem_downset μ x).mp hx with ⟨hx_dom, hx_lt⟩
    exact h hx_dom hx_lt
  · exact h ((A.mem_downset μ x).mpr ⟨hx_dom, hx_lt⟩)

/-- For a total complemented subset `A`, `A.IsLeastElem μ` is equivalent to the standard
constructive least-element specification `μ ∈ A.one ∧ ∀ x < μ, negNat (x ∈ A.one)`. -/
theorem IsTotal.isLeastElem_iff_negNat {A : ComplementedSubsetNat} (hA : A.IsTotal) (μ : ℕ) :
    A.IsLeastElem μ ↔ μ ∈ A.one ∧ ∀ x : ℕ, x < μ → negNat (x ∈ A.one) := by
  rw [isLeastElem_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx_lt ↦ ?_, fun h x hx_dom hx_lt ↦ ?_⟩
  · refine (negNat_def _).symm ▸ fun hx1 ↦ ?_
    have hx0 : x ∈ A.zero := h ((A.mem_dom x).mpr (Or.inl hx1)) hx_lt
    exact nat_ineq₁ rfl (A.disj hx1 hx0)
  · rcases (A.mem_dom x).mp (hA.mem_dom x) with hx1 | hx0
    · have hb : botNat := by
        have hn := h x hx_lt
        rw [negNat_def] at hn
        exact hn hx1
      exact False.elim ((topNat_iff.mp peano₁) (botNat_iff.mp hb))
    · exact hx0

/-- Minimal-logic lower-bound property: if `μ` is a least element of `A`, then `μ ≤ x` for every
`x ∈ A.one`. -/
theorem IsLeastElem.le_of_mem_one {A : ComplementedSubsetNat} {μ x : ℕ} (hμ : A.IsLeastElem μ)
    (hx : x ∈ A.one) : μ ≤ x := by
  refine nat_ge_of_negNat_lt ((negNat_def _).symm ▸ fun hlt ↦ ?_)
  have hx0 : x ∈ A.zero := ((A.isLeastElem_iff μ).mp hμ).2 ((A.mem_dom x).mpr (Or.inl hx)) hlt
  exact nat_ineq₁ rfl (A.disj hx hx0)

/-- Minimal-logic uniqueness of least elements of a complemented subset of `ℕ`. -/
theorem IsLeastElem.unique {A : ComplementedSubsetNat} {μ ν : ℕ} (hμ : A.IsLeastElem μ)
    (hν : A.IsLeastElem ν) : μ = ν :=
  Nat.le_antisymm (hμ.le_of_mem_one ((A.isLeastElem_iff ν).mp hν).1)
    (hν.le_of_mem_one ((A.isLeastElem_iff μ).mp hμ).1)

/-- If `0 ∈ A.one`, then `0` is the least element of `A`. -/
theorem isLeastElem_zero_of_mem_one {A : ComplementedSubsetNat} (h0 : 0 ∈ A.one) :
    A.IsLeastElem 0 :=
  (A.isLeastElem_iff 0).mpr ⟨h0, fun _ _ hx0 ↦ nomatch hx0⟩

/-- Minimal-logic proof that any complemented subset `A` possessing a least element `μ` is
downset located. -/
theorem IsLeastElem.isDownsetLocated {A : ComplementedSubsetNat} {μ : ℕ}
    (hμ : A.IsLeastElem μ) : A.IsDownsetLocated := by
  rw [isDownsetLocated_iff]
  intro x₁ hx₁
  have hle : μ ≤ x₁ := hμ.le_of_mem_one hx₁
  rcases (nat_ge_iff_eq_or_gt x₁ μ).mp hle with rfl | hlt
  · exact Or.inl ((A.isLeastElem_iff_downset_subset x₁).mp hμ).2
  · have hμ1 : μ ∈ A.one := ((A.isLeastElem_iff μ).mp hμ).1
    exact Or.inr ((overlapNat_iff_exists _ _).mpr
      ⟨μ, (A.mem_downset x₁ μ).mpr ⟨(A.mem_dom μ).mpr (Or.inl hμ1), hlt⟩, μ, hμ1, rfl⟩)

end ComplementedSubsetNat

/-! ### 4. The constructive least number principle `\mathrm{CLNP}` and applications -/

/-- General constructive least number principle `\mathrm{CLNP}`: an inhabited complemented subset
`A` of `ℕ` (`A.one.Nonempty`) has a least element if and only if `A` is downset located, proved
constructively via `\exists\mathrm{WF}_{\mathbb{N}}`. -/
theorem clnp {A : ComplementedSubsetNat} (hA : A.one.Nonempty) :
    (∃ μ : ℕ, A.IsLeastElem μ) ↔ A.IsDownsetLocated := by
  refine ⟨fun ⟨_, hμ⟩ ↦ hμ.isDownsetLocated, fun hloc ↦ ?_⟩
  rw [ComplementedSubsetNat.isDownsetLocated_iff] at hloc
  let Q_A : ℕ → Prop := fun x ↦ x ∈ A.one
  let P_A : ℕ → Prop := fun x ↦ x ∈ A.one ∧ A.downset x ⊆ A.zero
  have hstep : ∀ x : ℕ, Q_A x → P_A x ∨ ∃ y : ℕ, y < x ∧ Q_A y := by
    intro x hx
    rcases hloc hx with hsub | hov
    · exact Or.inl ⟨hx, hsub⟩
    · rcases (overlapNat_iff_exists _ _).mp hov with ⟨w, hw_down, y, hy1, hwy⟩
      exact Or.inr ⟨y, hwy ▸ ((A.mem_downset x w).mp hw_down).2, hy1⟩
  rcases (existsWFNat_iff.mp existsWFNat) hA hstep with ⟨μ, hμ1, hsub⟩
  exact ⟨μ, (A.isLeastElem_iff_downset_subset μ).mpr ⟨hμ1, hsub⟩⟩

/-- Constructive least number principle `\mathrm{CLNP}` stated for an explicit positive witness
`a₁ ∈ A.one` with `0 < a₁`: either `a₁` is already the least element of `A`, or a strictly
smaller witness `a₂ ≤ a₁ - 1 < a₁` in `A.one` initiates `\exists\mathrm{WF}_{\mathbb{N}}`. -/
theorem clnp_of_pos {A : ComplementedSubsetNat} {a₁ : ℕ} (ha₁ : a₁ ∈ A.one) (hpos : 0 < a₁) :
    (∃ μ : ℕ, A.IsLeastElem μ) ↔ A.IsDownsetLocated := by
  refine ⟨fun ⟨_, hμ⟩ ↦ hμ.isDownsetLocated, fun hloc ↦ ?_⟩
  rw [ComplementedSubsetNat.isDownsetLocated_iff] at hloc
  rcases hloc ha₁ with hsub | hov
  · exact ⟨a₁, (A.isLeastElem_iff_downset_subset a₁).mpr ⟨ha₁, hsub⟩⟩
  · rcases (overlapNat_iff_exists _ _).mp hov with ⟨w, hw_down, a₂, ha₂_one, hwa₂⟩
    have ha₂_le : a₂ ≤ a₁ - 1 := Nat.le_sub_one_of_lt (hwa₂ ▸ ((A.mem_downset a₁ w).mp hw_down).2)
    have ha₂_lt : a₂ < a₁ := lt_of_le_of_lt ha₂_le (Nat.sub_lt hpos Nat.zero_lt_one)
    let Q_A : ℕ → Prop := fun x ↦ x ∈ A.one ∧ x < a₁
    let P_A : ℕ → Prop := fun x ↦ x ∈ A.one ∧ A.downset x ⊆ A.zero
    have hstep : ∀ x : ℕ, Q_A x → P_A x ∨ ∃ y : ℕ, y < x ∧ Q_A y := by
      rintro x ⟨hx1, hxa₁⟩
      rcases hloc hx1 with hsub | hov'
      · exact Or.inl ⟨hx1, hsub⟩
      · rcases (overlapNat_iff_exists _ _).mp hov' with ⟨u, hu_down, y, hy1, huy⟩
        have hyx : y < x := huy ▸ ((A.mem_downset x u).mp hu_down).2
        exact Or.inr ⟨y, hyx, hy1, lt_trans hyx hxa₁⟩
    rcases (existsWFNat_iff.mp existsWFNat) ⟨a₂, ha₂_one, ha₂_lt⟩ hstep with ⟨μ, hμ1, hsub⟩
    exact ⟨μ, (A.isLeastElem_iff_downset_subset μ).mpr ⟨hμ1, hsub⟩⟩

/-- Sharpness of inhabitedness in `\mathrm{CLNP}`: `(∅, Set.univ)` is downset located, yet has no
least element. -/
theorem empty_isDownsetLocated_and_not_exists_isLeastElem :
    let E : ComplementedSubsetNat :=
      ⟨∅, Set.univ, (stronglyDisjointNat_iff ∅ Set.univ).mpr fun _ hx ↦ nomatch hx⟩
    E.IsDownsetLocated ∧ ¬ ∃ μ : ℕ, E.IsLeastElem μ := by
  refine ⟨(ComplementedSubsetNat.isDownsetLocated_iff _).mpr (fun _ hx ↦ nomatch hx), ?_⟩
  rintro ⟨μ, hμ⟩
  exact ((ComplementedSubsetNat.isLeastElem_iff _ μ).mp hμ).1

/-- Constructive derivation of `\mathrm{LNP}` from `\mathrm{PEM}_{\mathbb{N}}` and `\mathrm{CLNP}`
applied to `(S, strongComplNat S)`. -/
theorem leastNumberPrinciple_of_excludedMiddleNat (hPEM : ExcludedMiddleNat) :
    LeastNumberPrinciple := by
  rw [excludedMiddleNat_def] at hPEM
  rw [leastNumberPrinciple_def]
  intro S hS
  let A : ComplementedSubsetNat :=
    ⟨S, strongComplNat S, (stronglyDisjointNat_iff S (strongComplNat S)).mpr fun _ hx _ hy ↦
      nat_ineq₂ ((mem_strongComplNat S _).mp hy _ hx)⟩
  have htot : A.IsTotal := by
    rw [ComplementedSubsetNat.isTotal_iff]
    refine Set.eq_univ_of_forall fun x ↦ (A.mem_dom x).mpr ?_
    rcases hPEM (x ∈ S) with hxS | hnxS
    · exact Or.inl hxS
    · rw [negNat_def] at hnxS
      exact Or.inr ((mem_strongComplNat S x).mpr fun a ha ↦
        (nat_ineq₄ x a).elim (fun heq ↦ botNat_imp_ne (hnxS (heq.symm ▸ ha)) x a) id)
  rcases (clnp hS).mpr htot.isDownsetLocated with ⟨μ, hμ⟩
  exact ⟨μ, ((A.isLeastElem_iff μ).mp hμ).1, fun x hx ↦ hμ.le_of_mem_one hx⟩

/-- Constructive equivalence `\mathrm{LNP} \Leftrightarrow \mathrm{PEM}_{\mathbb{N}}` over minimal
arithmetic and `\mathrm{CLNP}`. -/
theorem leastNumberPrinciple_iff_excludedMiddleNat :
    LeastNumberPrinciple ↔ ExcludedMiddleNat :=
  ⟨leastNumberPrinciple_imp_excludedMiddleNat, leastNumberPrinciple_of_excludedMiddleNat⟩

/-! ### 5. Direct proof of prime divisibility via `\mathrm{CLNP}` -/

/-- Positive part `P^1(n) := {x > 1 | x ∣ n ∧ IsCompositeNat x}` of the composite/prime divisor
complemented subset associated to `n`. -/
def primeCompSubsetOne (n : ℕ) : Set ℕ :=
  {x : ℕ | 1 < x ∧ x ∣ n ∧ IsCompositeNat x}

/-- Negative part `P^0(n) := {x > 1 | x ∣ n ∧ Nat.Prime x}` of the composite/prime divisor
complemented subset associated to `n`. -/
def primeCompSubsetZero (n : ℕ) : Set ℕ :=
  {x : ℕ | 1 < x ∧ x ∣ n ∧ Nat.Prime x}

/-- Minimal-logic proof of `P^1(n) \Disj P^0(n)` from `not_prime_and_isCompositeNat`. -/
theorem primeCompSubset_stronglyDisjoint (n : ℕ) :
    StronglyDisjointNat (primeCompSubsetOne n) (primeCompSubsetZero n) := by
  rw [stronglyDisjointNat_iff]
  rintro x ⟨_, _, hcx⟩ y ⟨_, _, hpy⟩
  rcases nat_ineq₄ x y with heq | hne
  · exact botNat_imp_ne (not_prime_and_isCompositeNat (heq.symm ▸ hpy) hcx) x y
  · exact hne

/-- The complemented subset `\boldsymbol{P}(n) := (P^1(n), P^0(n))` of composite and prime
divisors `> 1` of `n`. -/
def primeCompSubset (n : ℕ) : ComplementedSubsetNat :=
  ⟨primeCompSubsetOne n, primeCompSubsetZero n, primeCompSubset_stronglyDisjoint n⟩

@[simp]
lemma primeCompSubset_one (n : ℕ) : (primeCompSubset n).one = primeCompSubsetOne n := by rfl

@[simp]
lemma primeCompSubset_zero (n : ℕ) : (primeCompSubset n).zero = primeCompSubsetZero n := by rfl

private lemma bounded_prime_or_composite_dvd (n k : ℕ) :
    (∀ y : ℕ, 1 < y → y ∣ n → y < k → Nat.Prime y) ∨
      (∃ y : ℕ, 1 < y ∧ y ∣ n ∧ y < k ∧ IsCompositeNat y) := by
  induction k with
  | zero => exact Or.inl fun _ _ _ hy0 ↦ nomatch hy0
  | succ m ih =>
    rcases ih with hall | ⟨y, h1y, hyn, hym, hcy⟩
    · rcases nat_lt_or_ge 1 m with h1m | hm1
      · rcases Decidable.em (m ∣ n) with hmn | hnmn
        · rcases prime_or_isCompositeNat h1m with hpm | hcm
          · refine Or.inl fun y h1y hyn hym1 ↦ ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hym1 with hym | rfl
            · exact hall y h1y hyn hym
            · exact hpm
          · exact Or.inr ⟨m, h1m, hmn, Nat.lt_succ_self m, hcm⟩
        · refine Or.inl fun y h1y hyn hym1 ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hym1 with hym | rfl
          · exact hall y h1y hyn hym
          · exact False.elim (hnmn hyn)
      · refine Or.inl fun y h1y _ hym1 ↦ ?_
        exact False.elim (Nat.not_lt_of_ge (le_trans (Nat.le_of_lt_succ hym1) hm1) h1y)
    · exact Or.inr ⟨y, h1y, hyn, Nat.lt_succ_of_lt hym, hcy⟩

/-- `primeCompSubset n` is constructively downset located for every `n : ℕ`, using the
decidability dichotomy `prime_or_isCompositeNat`. -/
theorem primeCompSubset_isDownsetLocated (n : ℕ) : (primeCompSubset n).IsDownsetLocated := by
  rw [ComplementedSubsetNat.isDownsetLocated_iff]
  intro x₁ _
  rcases bounded_prime_or_composite_dvd n x₁ with hall | ⟨y, h1y, hyn, hyx₁, hcy⟩
  · refine Or.inl fun y hy ↦ ?_
    rcases ((primeCompSubset n).mem_downset x₁ y).mp hy with ⟨hy_dom, hy_lt⟩
    rw [ComplementedSubsetNat.mem_dom, primeCompSubset_one, primeCompSubset_zero] at hy_dom
    rcases hy_dom with ⟨h1y, hyn, _⟩ | hy0
    · exact ⟨h1y, hyn, hall y h1y hyn hy_lt⟩
    · exact hy0
  · have hy1 : y ∈ (primeCompSubset n).one := ⟨h1y, hyn, hcy⟩
    exact Or.inr ((overlapNat_iff_exists _ _).mpr
      ⟨y, ((primeCompSubset n).mem_downset x₁ y).mpr
        ⟨((primeCompSubset n).mem_dom y).mpr (Or.inl hy1), hyx₁⟩, y, hy1, rfl⟩)

/-- Direct constructive proof via `\mathrm{CLNP}` (`clnp_of_pos` on `primeCompSubset n`) that
every composite natural number `n` is divisible by a prime number `p`. -/
theorem exists_prime_dvd_via_clnp {n : ℕ} (hn : IsCompositeNat n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n := by
  have hn1 : 1 < n := ((isCompositeNat_iff n).mp hn).1
  have hn_mem : n ∈ (primeCompSubset n).one := ⟨hn1, dvd_rfl, hn⟩
  rcases (clnp_of_pos hn_mem (Nat.zero_lt_of_lt hn1)).mpr (primeCompSubset_isDownsetLocated n)
    with ⟨μ, hμ⟩
  rcases ((primeCompSubset n).isLeastElem_iff μ).mp hμ with ⟨⟨_, hμn, hμ_comp⟩, hμ_min⟩
  rcases (isCompositeNat_iff μ).mp hμ_comp with ⟨_, y, hyμ, h1y, hy_lt⟩
  have hyn : y ∣ n := dvd_trans hyμ hμn
  have hy_dom : y ∈ (primeCompSubset n).dom := by
    rw [ComplementedSubsetNat.mem_dom, primeCompSubset_one, primeCompSubset_zero]
    rcases prime_or_isCompositeNat h1y with hpy | hcy
    · exact Or.inr ⟨h1y, hyn, hpy⟩
    · exact Or.inl ⟨h1y, hyn, hcy⟩
  have hy0 : y ∈ (primeCompSubset n).zero := hμ_min hy_dom hy_lt
  rw [primeCompSubset_zero] at hy0
  exact ⟨y, hy0.2.2, hy0.2.1⟩

end Papers.arxiv_2506_16433
