module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23703.LinearPolys
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Univariate Tropical Linear Differential Equations ($n = 1$)

Formalization of the first part of Section 3.1 of Grigoriev and Garay López, *Minimal solutions of
tropical linear differential systems* (`arXiv:2503.23703v1`), under standard Lean axioms:

- Proposition 3.6, Remark 3.7, Theorem 3.8:
  non-holonomicity via `singSet1 k = V(A_k)` and structure of `highPart1` / `finPart1`.
- Theorem 3.9: configurations `UnivariateConfig`, partition `{configCell k C}` of
  `(singSet1 k)ᶜ` into traces of `TauCeti.IsConvexPolyhedron` difference-constraint polyhedra,
  full dimension `k + 1` of `canonicalConfig k`, and codimension `≥ 1` when `C.low.Nonempty`.
- Proposition 3.13 and Remark 3.14: regularity, bound
  `|μ(Sol(P))| ≤ k`, and tropical discriminant `tropicalDiscriminant1 k`.

The existence criterion (Theorem 3.16), worked examples (`k = 1` and `P = 0`), and
tropical solutions at $\infty$ (Lemma 3.18 and Corollary 3.19) are in
`Papers.arxiv_2503_23703.UnivariateExistence`.
-/

public section

namespace Papers.arxiv_2503_23703

section HolonomicAndDecomp

/-- Membership in `solSet1 P` unfolded to `IsSol1 P S`. -/
theorem mem_solSet1_aux {k : ℕ} {P : TLDE1 k} {S : Set ℕ} :
    S ∈ solSet1 P ↔ IsSol1 P S := Iff.rfl

/-- Characterization of membership in `minSolSet1 P` as a minimal nonempty solution. -/
theorem mem_minSolSet1_aux {k : ℕ} {P : TLDE1 k} {S : Set ℕ} :
    S ∈ minSolSet1 P ↔
      (IsSol1 P S ∧ S ≠ ∅) ∧ ∀ T, IsSol1 P T → T ≠ ∅ → T ⊆ S → S ⊆ T :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hT hTne hTS ↦ h2 ⟨hT, hTne⟩ hTS⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun T ⟨hT, hTne⟩ hTS ↦ h2 T hT hTne hTS⟩⟩

private theorem isHolonomic1_aux {k : ℕ} {P : TLDE1 k} :
    IsHolonomic1 P ↔ (minSolSet1 P).Finite := Iff.rfl

/-- A nonempty proper subset of `{a, b}` is either `{a}` or `{b}`. -/
theorem subset_pair_cases {α : Type*} {a b : α} {T : Set α}
    (hTsub : T ⊆ {a, b}) (hTne : T ≠ ∅) (hnot : ¬ ({a, b} : Set α) ⊆ T) :
    T = {a} ∨ T = {b} := by
  obtain ⟨x, hx, hxT⟩ := Set.not_subset.mp hnot
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hTne
  rcases hx with rfl | rfl
  · refine Or.inr (Set.Subset.antisymm
      (fun z hz ↦ (hTsub hz).resolve_left fun h ↦ hxT (h ▸ hz)) ?_)
    exact Set.singleton_subset_iff.mpr ((hTsub hy).resolve_left (fun h ↦ hxT (h ▸ hy)) ▸ hy)
  · refine Or.inl (Set.Subset.antisymm
      (fun z hz ↦ (hTsub hz).resolve_right fun h ↦ hxT (h ▸ hz)) ?_)
    exact Set.singleton_subset_iff.mpr ((hTsub hy).resolve_right (fun h ↦ hxT (h ▸ hy)) ▸ hy)

private theorem isSol1_singleton_of_pair_lt {k : ℕ} {P : TLDE1 k} {a b : ℕ}
    (hsol : IsSol1 P {a, b}) (hlt : evalA1 P a < evalA1 P b) : IsSol1 P {a} := by
  have hunion : ({a, b} : Set ℕ) = {a} ∪ {b} := by ext x; simp [or_comm]
  have heval : tropEval1 P {a, b} = ((evalA1 P a : ℤ) : WithTop ℤ) := by
    rw [hunion, tropEval1_union, ← coe_evalA1_eq_tropEval1_singleton,
      ← coe_evalA1_eq_tropEval1_singleton]
    exact min_eq_left (WithTop.coe_le_coe.mpr hlt.le)
  rcases isSol1_iff.mp hsol with htop | ⟨i₁, i₂, h12, h1, h2⟩
  · exact absurd (heval.symm.trans htop) WithTop.coe_ne_top
  · have hfrom : ∀ i, tlde1Term P {a, b} i = ((evalA1 P a : ℤ) : WithTop ℤ) →
        tlde1Term P {a} i = ((evalA1 P a : ℤ) : WithTop ℤ) := fun i hi ↦ by
      rw [hunion, tlde1Term_union] at hi
      have hbgt : ((evalA1 P a : ℤ) : WithTop ℤ) < tlde1Term P {b} i :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt)
          (coe_evalA1_eq_tropEval1_singleton P b ▸ Finset.inf_le (Finset.mem_univ i))
      rcases min_cases (tlde1Term P {a} i) (tlde1Term P {b} i) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact hm.symm.trans hi
      · exact absurd (hm.symm.trans hi) hbgt.ne'
    rw [isSol1_iff, ← coe_evalA1_eq_tropEval1_singleton]
    exact Or.inr ⟨i₁, i₂, h12, hfrom i₁ (h1.trans heval), hfrom i₂ (h2.trans heval)⟩

/-- If `p < q` and `evalA1 P p = evalA1 P q`, then `{p, q}` is a solution of `P`. -/
theorem isSol1_pair_of_evalA1_eq {k : ℕ} {P : TLDE1 k} {p q : ℕ} (hpq : p < q)
    (heq : evalA1 P p = evalA1 P q) : IsSol1 P {p, q} := by
  have hunion : ({p, q} : Set ℕ) = {p} ∪ {q} := by ext x; simp [or_comm]
  have heval : tropEval1 P {p, q} = ((evalA1 P p : ℤ) : WithTop ℤ) := by
    rw [hunion, tropEval1_union, ← coe_evalA1_eq_tropEval1_singleton,
      ← coe_evalA1_eq_tropEval1_singleton, heq, min_self]
  obtain ⟨i₁, hi₁, hA1⟩ := exists_evalA1_eq P p
  obtain ⟨i₂, hi₂, hA2⟩ := exists_evalA1_eq P q
  have h12 : i₁ ≠ i₂ := fun h ↦ by subst h; have := evalA1_le P i₁ hi₁; omega
  have hterm : ∀ {s : ℕ} {i : Fin (k + 1)}, s ∈ ({p, q} : Set ℕ) → i.1 ≤ s →
      evalA1 P p = P i + (s : ℤ) - (i.1 : ℤ) → tlde1Term P {p, q} i = tropEval1 P {p, q} := by
    intro s i hs his hA
    refine le_antisymm ?_ (Finset.inf_le (Finset.mem_univ i))
    rw [heval, tlde1Term_def, hA]
    calc (P i : WithTop ℤ) + tropVal {p, q} i.1
        ≤ (P i : WithTop ℤ) + (((s : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ) :=
          add_le_add_right (tropVal_le_of_mem hs his) _
      _ = (((P i + (s : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ)) := by
          rw [← WithTop.coe_add]; congr 1; omega
  exact isSol1_iff.mpr (Or.inr ⟨i₁, i₂, h12, hterm (by simp) hi₁ hA1,
    hterm (by simp) hi₂ (heq.trans hA2)⟩)

/-- A singleton `{p}` belongs to `minSolSet1 P` iff `IsInHyperplaneA1 P p`. -/
theorem singleton_mem_minSolSet1_iff {k : ℕ} {P : TLDE1 k} {p : ℕ} :
    ({p} : Set ℕ) ∈ minSolSet1 P ↔ IsInHyperplaneA1 P p := by
  rw [mem_minSolSet1_aux, isInHyperplaneA1_def]
  refine ⟨fun h ↦ h.1.1, fun hsol ↦ ⟨⟨hsol, Set.singleton_ne_empty p⟩, fun T _ hTne hTsub ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hTne
  exact fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ (Set.mem_singleton_iff.mp (hTsub hx)) ▸ hx

/-- Exact characterization of two-element minimal solutions `{p, q}` (`p < q`) of `P : TLDE1 k`. -/
theorem pair_mem_minSolSet1_iff {k : ℕ} {P : TLDE1 k} {p q : ℕ} (hpq : p < q) :
    ({p, q} : Set ℕ) ∈ minSolSet1 P ↔
      ¬ IsInHyperplaneA1 P p ∧ ¬ IsInHyperplaneA1 P q ∧ evalA1 P p = evalA1 P q := by
  rw [mem_minSolSet1_aux, isInHyperplaneA1_def, isInHyperplaneA1_def]
  constructor
  · rintro ⟨⟨hsol, _⟩, hmin⟩
    have hnp : ¬ IsSol1 P {p} := fun hp ↦ by
      have hq : q ∈ ({p} : Set ℕ) :=
        hmin {p} hp (Set.singleton_ne_empty p)
          (fun _ hx ↦ Or.inl (Set.mem_singleton_iff.mp hx)) (Set.mem_insert_of_mem p rfl)
      simp only [Set.mem_singleton_iff] at hq; omega
    have hnq : ¬ IsSol1 P {q} := fun hq ↦ by
      have hp : p ∈ ({q} : Set ℕ) :=
        hmin {q} hq (Set.singleton_ne_empty q)
          (fun _ hx ↦ Or.inr (Set.mem_singleton_iff.mp hx)) (Set.mem_insert p {q})
      simp only [Set.mem_singleton_iff] at hp; omega
    refine ⟨hnp, hnq, ?_⟩
    rcases lt_trichotomy (evalA1 P p) (evalA1 P q) with hlt | heq | hgt
    · exact absurd (isSol1_singleton_of_pair_lt hsol hlt) hnp
    · exact heq
    · exact absurd (isSol1_singleton_of_pair_lt (Set.pair_comm p q ▸ hsol) hgt) hnq
  · rintro ⟨hnp, hnq, heq⟩
    refine ⟨⟨isSol1_pair_of_evalA1_eq hpq heq, Set.nonempty_iff_ne_empty.mp ⟨p, by simp⟩⟩,
      fun T hT hTne hTsub ↦ ?_⟩
    by_contra hnot
    rcases subset_pair_cases hTsub hTne hnot with rfl | rfl
    · exact hnp hT
    · exact hnq hT

/-- Univariate Proposition 3.3 (i): `{p, q} ∈ minSolSet1 P` with `p < q` implies
`p < k`. -/
theorem minSol1_pair_lt {k : ℕ} {P : TLDE1 k} {p q : ℕ} (hS : ({p, q} : Set ℕ) ∈ minSolSet1 P)
    (hpq : p < q) : p < k := by
  have heq := ((pair_mem_minSolSet1_iff hpq).mp hS).2.2
  by_contra hge; have hkp : k ≤ p := Nat.le_of_not_lt hge
  rw [evalA1_eq_add_sub_of_ge P hkp, evalA1_eq_add_sub_of_ge P (le_trans hkp hpq.le)] at heq
  omega

/-- Univariate Proposition 3.3 (ii): uniqueness of `q ≥ k` for a given `p < k`. -/
theorem minSol1_high_exp_unique {k : ℕ} {P : TLDE1 k} {p q₁ q₂ : ℕ}
    (hS₁ : ({p, q₁} : Set ℕ) ∈ minSolSet1 P) (hS₂ : ({p, q₂} : Set ℕ) ∈ minSolSet1 P)
    (hp : p < k) (hq₁ : k ≤ q₁) (hq₂ : k ≤ q₂) : q₁ = q₂ := by
  have h1 := ((pair_mem_minSolSet1_iff (lt_of_lt_of_le hp hq₁)).mp hS₁).2.2
  have h2 := ((pair_mem_minSolSet1_iff (lt_of_lt_of_le hp hq₂)).mp hS₂).2.2
  rw [evalA1_eq_add_sub_of_ge P hq₁] at h1; rw [evalA1_eq_add_sub_of_ge P hq₂] at h2; omega

/-- For `k ≤ s`, `{s}` is a solution of `P` iff `P ∈ V(A_k)`. -/
theorem isSol1_singleton_of_ge_iff {k : ℕ} {P : TLDE1 k} {s : ℕ} (hs : k ≤ s) :
    IsSol1 P {s} ↔ IsInHyperplaneA1 P k := by
  rw [← isInHyperplaneA1_def, isInHyperplaneA1_iff_of_ge hs]

/-- Singular locus $\mathrm{Sing} = V(A_k) \subseteq \mathbb{Z}^{k+1}$
(Remark 3.7). -/
@[expose]
def singSet1 (k : ℕ) : Set (TLDE1 k) := {P | IsInHyperplaneA1 P k}

/-- Membership in `singSet1 k`. -/
@[simp, grind =]
theorem mem_singSet1_iff {k : ℕ} {P : TLDE1 k} : P ∈ singSet1 k ↔ IsInHyperplaneA1 P k := Iff.rfl

/-- Proposition 3.6: if `P ∈ singSet1 k`, then `{q}` is a solution for all
`q ≥ k`. -/
theorem isSol1_singleton_of_mem_singSet1 {k : ℕ} {P : TLDE1 k} (hP : P ∈ singSet1 k)
    {q : ℕ} (hq : k ≤ q) : IsSol1 P {q} :=
  (isSol1_singleton_of_ge_iff hq).mpr hP

private theorem mem_highPart1_iff_aux {k : ℕ} {P : TLDE1 k} {S : Set ℕ} :
    S ∈ highPart1 P ↔ IsInHyperplaneA1 P k ∧ ∃ i : ℕ, S = {i + k} := by
  rw [mem_highPart1_iff]
  constructor
  · rintro ⟨hS, hord⟩
    obtain ⟨p, q, hpq, rfl⟩ := exists_pair_of_mem_minSolSet1 hS
    have hord_eq : setOrd ({p, q} : Set ℕ) = ((p : ℤ) : WithTop ℤ) := by
      rw [setOrd_insert, setOrd_singleton,
        min_eq_left (WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr hpq))]
    rw [hord_eq, WithTop.coe_le_coe] at hord
    have hkp : k ≤ p := Int.ofNat_le.mp hord
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff, isInHyperplaneA1_iff_of_ge hkp] at hS
      exact ⟨hS, p - k, by rw [Set.pair_eq_singleton, Nat.sub_add_cancel hkp]⟩
    · exact absurd (minSol1_pair_lt hS hlt) (not_lt.mpr hkp)
  · rintro ⟨hk, i, rfl⟩
    refine ⟨?_, by rw [setOrd_singleton, WithTop.coe_le_coe]; omega⟩
    rw [singleton_mem_minSolSet1_iff, isInHyperplaneA1_iff_of_ge (Nat.le_add_left k i)]; exact hk

/-- Theorem 3.8 (i): if `P ∉ V(A_k)`, then `highPart1 P = ∅`. -/
theorem highPart1_eq_empty_of_not_mem_singSet1 {k : ℕ} {P : TLDE1 k}
    (hP : ¬ IsInHyperplaneA1 P k) : highPart1 P = ∅ := by
  ext S; rw [mem_highPart1_iff_aux]; simp [hP]

/-- Theorem 3.8 (i): if `P ∈ V(A_k)`, then `highPart1 P = {{i + k} | i : ℕ}`. -/
theorem highPart1_eq_of_mem_singSet1 {k : ℕ} {P : TLDE1 k} (hP : IsInHyperplaneA1 P k) :
    highPart1 P = {S | ∃ i : ℕ, S = {i + k}} := by
  ext S; rw [mem_highPart1_iff_aux]; simp [hP]

/-- Theorem 3.8 (ii): form and uniqueness of elements of `finPart1 P`. -/
theorem mem_finPart1_cases {k : ℕ} {P : TLDE1 k} {S : Set ℕ} (hS : S ∈ finPart1 P) :
    ∃ p q : ℕ, S = {p, q} ∧
      ((p ≤ q ∧ q < k) ∨
       (¬ IsInHyperplaneA1 P k ∧ p < k ∧ k ≤ q ∧
          ∀ q', k ≤ q' → ({p, q'} : Set ℕ) ∈ minSolSet1 P → q' = q)) := by
  obtain ⟨hmin, hord⟩ := mem_finPart1_iff.mp hS
  obtain ⟨p, q, hpq, rfl⟩ := exists_pair_of_mem_minSolSet1 hmin
  have hord_eq : setOrd ({p, q} : Set ℕ) = ((p : ℤ) : WithTop ℤ) := by
    rw [setOrd_insert, setOrd_singleton,
      min_eq_left (WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr hpq))]
  rw [hord_eq, WithTop.coe_le_coe] at hord
  have hpk : p < k := by omega
  refine ⟨p, q, rfl, ?_⟩
  by_cases hqk : q < k
  · exact Or.inl ⟨hpq, hqk⟩
  · have hkq : k ≤ q := Nat.le_of_not_lt hqk
    have hnotq := ((pair_mem_minSolSet1_iff (lt_of_lt_of_le hpk hkq)).mp hmin).2.1
    rw [isInHyperplaneA1_iff_of_ge hkq] at hnotq
    exact Or.inr ⟨hnotq, hpk, hkq, fun _ hq' hm' ↦ minSol1_high_exp_unique hm' hmin hpk hq' hkq⟩

/-- Theorem 3.8 (ii): `finPart1 P` is finite. -/
theorem finPart1_finite {k : ℕ} (P : TLDE1 k) : (finPart1 P).Finite := by
  let f : Fin k × Fin k → Set ℕ := fun x ↦ {x.1.1, x.2.1}
  let g : Fin k → Set ℕ := fun p ↦ {p.1, (evalA1 P p.1 - evalA1 P k + k).toNat}
  refine (((Set.toFinite Set.univ).image f).union ((Set.toFinite Set.univ).image g)).subset ?_
  intro S hS
  obtain ⟨p, q, rfl, ⟨hpq, hqk⟩ | ⟨_, hpk, hkq, _⟩⟩ := mem_finPart1_cases hS
  · exact Or.inl ⟨(⟨p, lt_of_le_of_lt hpq hqk⟩, ⟨q, hqk⟩), Set.mem_univ _, rfl⟩
  · have heq := ((pair_mem_minSolSet1_iff (lt_of_lt_of_le hpk hkq)).mp
      (mem_finPart1_iff.mp hS).1).2.2
    rw [evalA1_eq_add_sub_of_ge P hkq] at heq
    have hqeq : (evalA1 P p - evalA1 P k + k).toNat = q := by omega
    exact Or.inr ⟨⟨p, hpk⟩, Set.mem_univ _, by simp only [g, hqeq]⟩

/-- Proposition 3.6: `P` is non-holonomic iff `{s}` is a solution for some
`s ≥ k`. -/
theorem not_isHolonomic1_iff_exists_singleton_ge {k : ℕ} {P : TLDE1 k} :
    ¬ IsHolonomic1 P ↔ ∃ s : ℕ, k ≤ s ∧ IsSol1 P {s} := by
  rw [isHolonomic1_aux]
  constructor
  · intro hinf; by_contra hno; push Not at hno
    have hnotk : ¬ IsInHyperplaneA1 P k := fun hk ↦
      hno k le_rfl ((isSol1_singleton_of_ge_iff le_rfl).mpr hk)
    refine hinf ((finPart1_finite P).subset fun S hS ↦ mem_finPart1_iff.mpr ⟨hS, fun hord ↦ ?_⟩)
    have hmem : S ∈ highPart1 P := mem_highPart1_iff.mpr ⟨hS, hord⟩
    rw [highPart1_eq_empty_of_not_mem_singSet1 hnotk] at hmem; exact hmem
  · rintro ⟨s, hks, hsol⟩ hfin
    have hk := (isSol1_singleton_of_ge_iff hks).mp hsol
    have hinj : Function.Injective (fun i : ℕ ↦ ({i + k} : Set ℕ)) := fun i j hij ↦ by
      have := Set.singleton_injective hij; omega
    exact (Set.infinite_range_of_injective hinj) (hfin.subset <| by
      rintro S ⟨i, rfl⟩
      rw [singleton_mem_minSolSet1_iff, isInHyperplaneA1_iff_of_ge (Nat.le_add_left k i)]
      exact hk)

/-- Remark 3.7: `P` is non-holonomic iff `P ∈ singSet1 k`. -/
theorem not_isHolonomic1_iff_mem_singSet1 {k : ℕ} {P : TLDE1 k} :
    ¬ IsHolonomic1 P ↔ P ∈ singSet1 k := by
  rw [not_isHolonomic1_iff_exists_singleton_ge, mem_singSet1_iff]
  exact ⟨fun ⟨_, hks, hs⟩ ↦ (isSol1_singleton_of_ge_iff hks).mp hs,
    fun hk ↦ ⟨k, le_rfl, (isSol1_singleton_of_ge_iff le_rfl).mpr hk⟩⟩

/-- Theorem 3.8 (i): `P` is holonomic iff `P ∉ V(A_k)`. -/
theorem isHolonomic1_iff_not_isInHyperplaneA1 {k : ℕ} {P : TLDE1 k} :
    IsHolonomic1 P ↔ ¬ IsInHyperplaneA1 P k := by
  rw [← not_iff_not, not_not]; exact not_isHolonomic1_iff_mem_singSet1

end HolonomicAndDecomp

/-! ### Configurations and polyhedral decomposition (Theorem 3.9) -/

section ConfigurationsAndPolyhedra

/-- Configuration of minimal solutions of a holonomic univariate TLDE of order `k`. -/
@[ext]
structure UnivariateConfig (k : ℕ) where
  /-- Low pairs `(p, q)` (`p ≤ q < k`) representing minimal solutions `{p, q}`. -/
  low : Finset (Fin k × Fin k)
  /-- Star indices `p < k` representing minimal solutions `{p, ⋆}` with `⋆ ≥ k`. -/
  stars : Finset (Fin k)

/-- There are finitely many configurations of order `k`. -/
theorem finite_univariateConfig (k : ℕ) : Finite (UnivariateConfig k) :=
  Finite.of_injective (fun C : UnivariateConfig k ↦ (C.low, C.stars)) fun C₁ C₂ h ↦ by
    cases C₁; cases C₂; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]

/-- The configuration `configOf P` of minimal solutions of `P : TLDE1 k`. -/
@[expose]
noncomputable def configOf {k : ℕ} (P : TLDE1 k) : UnivariateConfig k where
  low := @Finset.filter (Fin k × Fin k)
    (fun pq ↦ pq.1 ≤ pq.2 ∧ ({pq.1.1, pq.2.1} : Set ℕ) ∈ minSolSet1 P)
    (Classical.decPred _) Finset.univ
  stars := @Finset.filter (Fin k)
    (fun p ↦ ∃ q : ℕ, k ≤ q ∧ ({p.1, q} : Set ℕ) ∈ minSolSet1 P)
    (Classical.decPred _) Finset.univ

/-- Membership in `(configOf P).low`. -/
@[simp, grind =]
theorem mem_configOf_low_iff {k : ℕ} {P : TLDE1 k} {pq : Fin k × Fin k} :
    pq ∈ (configOf P).low ↔ pq.1 ≤ pq.2 ∧ ({pq.1.1, pq.2.1} : Set ℕ) ∈ minSolSet1 P := by
  simp [configOf]

/-- Membership in `(configOf P).stars`. -/
@[simp, grind =]
theorem mem_configOf_stars_iff {k : ℕ} {P : TLDE1 k} {p : Fin k} :
    p ∈ (configOf P).stars ↔ ∃ q : ℕ, k ≤ q ∧ ({p.1, q} : Set ℕ) ∈ minSolSet1 P := by
  simp [configOf]

/-- Configuration cell $U_C \subseteq \mathbb{Z}^{k+1}$ of holonomic TLDEs with
configuration `C`. -/
@[expose]
def configCell (k : ℕ) (C : UnivariateConfig k) : Set (TLDE1 k) :=
  {P | IsHolonomic1 P ∧ configOf P = C}

/-- Membership in `configCell k C`. -/
@[simp, grind =]
theorem mem_configCell_iff {k : ℕ} {C : UnivariateConfig k} {P : TLDE1 k} :
    P ∈ configCell k C ↔ IsHolonomic1 P ∧ configOf P = C := Iff.rfl

/-- Distinct configurations have disjoint cells `configCell k C`. -/
theorem pairwiseDisjoint_configCell (k : ℕ) :
    Pairwise fun C₁ C₂ : UnivariateConfig k ↦ Disjoint (configCell k C₁) (configCell k C₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)

/-- Theorem 3.9 (partition): `{configCell k C}` partitions `(singSet1 k)ᶜ`. -/
theorem iUnion_configCell_eq_compl_singSet1 (k : ℕ) :
    ⋃ C : UnivariateConfig k, configCell k C = (singSet1 k)ᶜ := by
  ext P
  simp only [Set.mem_iUnion, mem_configCell_iff, Set.mem_compl_iff, mem_singSet1_iff,
    isHolonomic1_iff_not_isInHyperplaneA1]
  exact ⟨fun ⟨_, hhol, _⟩ ↦ hhol, fun hhol ↦ ⟨configOf P, hhol, rfl⟩⟩

/-- Canonical generic configuration $C_0 = \{\{i, \star\} \mid 0 \le i < k\}$. -/
@[expose]
def canonicalConfig (k : ℕ) : UnivariateConfig k := ⟨∅, Finset.univ⟩

/-- `(canonicalConfig k).low = ∅`. -/
@[simp, grind =]
theorem canonicalConfig_low (k : ℕ) : (canonicalConfig k).low = ∅ := rfl

/-- `(canonicalConfig k).stars = Finset.univ`. -/
@[simp, grind =]
theorem canonicalConfig_stars (k : ℕ) : (canonicalConfig k).stars = Finset.univ := rfl

private noncomputable def diffAffineMap {k : ℕ} (j l : Fin (k + 1)) (c : ℤ) :
    (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := x j - x l - (c : ℝ)
  linear :=
    { toFun := fun v ↦ v j - v l
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  map_vadd' p v := by simp; ring
  cont := by fun_prop

private theorem diffAffineMap_apply {k : ℕ} (j l : Fin (k + 1)) (c : ℤ) (x : Fin (k + 1) → ℝ) :
    diffAffineMap j l c x = x j - x l - (c : ℝ) := rfl

/-- Real convex polyhedron cut out by integer difference constraints `x j - x l ≤ c`. -/
@[expose]
def diffPolyhedronReal (k : ℕ) (I : Finset (Fin (k + 1) × Fin (k + 1) × ℤ)) :
    Set (Fin (k + 1) → ℝ) :=
  {x | ∀ c ∈ I, x c.1 - x c.2.1 ≤ (c.2.2 : ℝ)}

/-- Membership in `diffPolyhedronReal k I`. -/
@[simp, grind =]
theorem mem_diffPolyhedronReal_iff {k : ℕ} {I : Finset (Fin (k + 1) × Fin (k + 1) × ℤ)}
    {x : Fin (k + 1) → ℝ} :
    x ∈ diffPolyhedronReal k I ↔ ∀ c ∈ I, x c.1 - x c.2.1 ≤ (c.2.2 : ℝ) := Iff.rfl

/-- Every `diffPolyhedronReal k I` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_diffPolyhedronReal (k : ℕ)
    (I : Finset (Fin (k + 1) × Fin (k + 1) × ℤ)) :
    TauCeti.IsConvexPolyhedron (diffPolyhedronReal k I) := by
  have heq : diffPolyhedronReal k I =
      {x : Fin (k + 1) → ℝ | ∀ c : I, diffAffineMap c.1.1 c.1.2.1 c.1.2.2 x ≤ 0} := by
    ext x
    simp only [mem_diffPolyhedronReal_iff, Set.mem_ofPred_eq, Subtype.forall, diffAffineMap_apply]
    exact forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall fun c : I ↦ diffAffineMap c.1.1 c.1.2.1 c.1.2.2

private abbrev BranchIdx (k : ℕ) :=
  (Fin (k + 1) → Finset (Fin (k + 1))) × (Fin (k + 1) × Fin (k + 1) → Bool)

private def isValidBranch {k : ℕ} (b : BranchIdx k) : Prop :=
  (∀ α : Fin (k + 1), (b.1 α).Nonempty ∧ ∀ i ∈ b.1 α, i.1 ≤ α.1) ∧ (b.1 (Fin.last k)).card = 1

private def branchRep {k : ℕ} (M : Fin (k + 1) → Finset (Fin (k + 1))) (α : Fin (k + 1)) :
    Fin (k + 1) :=
  if h : (M α).Nonempty then (M α).min' h else 0

private def branchConfig {k : ℕ} (b : BranchIdx k) : UnivariateConfig k where
  low := Finset.univ.filter fun pq : Fin k × Fin k ↦
    (pq.1 = pq.2 ∧ 1 < (b.1 pq.1.castSucc).card) ∨
    (pq.1 < pq.2 ∧ (b.1 pq.1.castSucc).card = 1 ∧ (b.1 pq.2.castSucc).card = 1 ∧
      b.2 (pq.1.castSucc, pq.2.castSucc) = true ∧ b.2 (pq.2.castSucc, pq.1.castSucc) = true)
  stars := Finset.univ.filter fun p : Fin k ↦
    (b.1 p.castSucc).card = 1 ∧ b.2 (Fin.last k, p.castSucc) = true

private def branchConstraints {k : ℕ} (b : BranchIdx k) :
    Finset (Fin (k + 1) × Fin (k + 1) × ℤ) :=
  (Finset.univ.biUnion fun α : Fin (k + 1) ↦ (b.1 α).biUnion fun i₁ ↦
    (Finset.univ.filter fun i₂ : Fin (k + 1) ↦ i₂.1 ≤ α.1).image fun i₂ ↦
      (i₁, i₂, (i₁.1 : ℤ) - (i₂.1 : ℤ) - if i₂ ∈ b.1 α then 0 else 1)) ∪
  Finset.univ.image fun ab : Fin (k + 1) × Fin (k + 1) ↦
    let ma := branchRep b.1 ab.1; let mb := branchRep b.1 ab.2
    let d : ℤ := ((ab.2.1 : ℤ) - (mb.1 : ℤ)) - ((ab.1.1 : ℤ) - (ma.1 : ℤ))
    if b.2 ab then (ma, mb, d) else (mb, ma, -d - 1)

private theorem mem_stars_iff_of_holonomic {k : ℕ} {P : TLDE1 k} (hhol : ¬ IsInHyperplaneA1 P k)
    {p : Fin k} :
    p ∈ (configOf P).stars ↔ ¬ IsInHyperplaneA1 P p.1 ∧ evalA1 P k ≤ evalA1 P p.1 := by
  rw [mem_configOf_stars_iff]
  constructor
  · rintro ⟨q, hkq, hmin⟩
    obtain ⟨hnp, _, heq⟩ := (pair_mem_minSolSet1_iff (lt_of_lt_of_le p.2 hkq)).mp hmin
    rw [evalA1_eq_add_sub_of_ge P hkq] at heq; exact ⟨hnp, by omega⟩
  · rintro ⟨hnp, hle⟩
    let q : ℕ := (evalA1 P p.1 - evalA1 P k + k).toNat
    have hkq : k ≤ q := by omega
    refine ⟨q, hkq, (pair_mem_minSolSet1_iff (lt_of_lt_of_le p.2 hkq)).mpr ⟨hnp, ?_, ?_⟩⟩
    · rw [isInHyperplaneA1_iff_of_ge hkq]; exact hhol
    · rw [evalA1_eq_add_sub_of_ge P hkq]; omega

private theorem mem_branchConstraints_iff {k : ℕ} {b : BranchIdx k} (hb : isValidBranch b)
    {P : TLDE1 k} :
    (fun j ↦ (P j : ℝ)) ∈ diffPolyhedronReal k (branchConstraints b) ↔
      (∀ α i : Fin (k + 1), i.1 ≤ α.1 →
        (i ∈ b.1 α ↔ P i + (α.1 : ℤ) - (i.1 : ℤ) = evalA1 P α.1)) ∧
      (∀ α β : Fin (k + 1), b.2 (α, β) = true ↔ evalA1 P α.1 ≤ evalA1 P β.1) := by
  have hint : (fun j ↦ (P j : ℝ)) ∈ diffPolyhedronReal k (branchConstraints b) ↔
      ∀ c ∈ branchConstraints b, P c.1 - P c.2.1 ≤ c.2.2 := by
    simp only [mem_diffPolyhedronReal_iff]; exact forall₂_congr fun _ _ ↦ by exact_mod_cast Iff.rfl
  rw [hint]
  have hrep : ∀ α, branchRep b.1 α ∈ b.1 α := fun α ↦ by
    simp only [branchRep, dite_eq_left (hb.1 α).1]; exact Finset.min'_mem _ (hb.1 α).1
  constructor
  · intro hP
    have hmin_le : ∀ α i₁ i₂, i₁ ∈ b.1 α → i₂.1 ≤ α.1 →
        P i₁ - P i₂ ≤ (i₁.1 : ℤ) - (i₂.1 : ℤ) - if i₂ ∈ b.1 α then 0 else 1 := fun α i₁ i₂ h1 h2 ↦
      hP (i₁, i₂, _) (by
        simp only [branchConstraints, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨α, i₁, h1, i₂, h2, rfl⟩)
    have hval : ∀ α, ∀ i ∈ b.1 α, evalA1 P α.1 = P i + (α.1 : ℤ) - (i.1 : ℤ) := fun α i hi ↦
      le_antisymm (evalA1_le P i ((hb.1 α).2 i hi)) (le_evalA1_iff.mpr fun j hj ↦ by
        have := hmin_le α i j hi hj; split_ifs at this <;> omega)
    have hM_eq : ∀ α i : Fin (k + 1), i.1 ≤ α.1 →
        (i ∈ b.1 α ↔ P i + (α.1 : ℤ) - (i.1 : ℤ) = evalA1 P α.1) := fun α i hi ↦
      ⟨fun h ↦ (hval α i h).symm, fun heq ↦ by
        by_contra hnot; obtain ⟨j, hj⟩ := (hb.1 α).1
        have h1 := hmin_le α j i hj hi; rw [ite_eq_right hnot] at h1; have := hval α j hj; omega⟩
    refine ⟨hM_eq, fun α β ↦ ?_⟩
    have hα := hval α (branchRep b.1 α) (hrep α)
    have hβ := hval β (branchRep b.1 β) (hrep β)
    have hcmp := hP _ (by
      simp only [branchConstraints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨(α, β), rfl⟩)
    cases hbb : b.2 (α, β)
    · simp only [hbb, Bool.false_eq_true, ite_false, false_iff] at hcmp ⊢; omega
    · simp only [hbb, ite_true, true_iff] at hcmp ⊢; omega
  · rintro ⟨hM_eq, hcmp_eq⟩ c hc
    simp only [branchConstraints, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨α, i₁, hi₁, i₂, hi₂, rfl⟩ | ⟨⟨α, β⟩, rfl⟩
    · have h1 := (hM_eq α i₁ ((hb.1 α).2 i₁ hi₁)).mp hi₁
      have hle := evalA1_le P i₂ hi₂
      dsimp only; split_ifs with h2
      · have := (hM_eq α i₂ hi₂).mp h2; omega
      · have : P i₂ + (α.1 : ℤ) - (i₂.1 : ℤ) ≠ evalA1 P α.1 := fun h ↦ h2 ((hM_eq α i₂ hi₂).mpr h)
        omega
    · have hα := (hM_eq α (branchRep b.1 α) ((hb.1 α).2 _ (hrep α))).mp (hrep α)
      have hβ := (hM_eq β (branchRep b.1 β) ((hb.1 β).2 _ (hrep β))).mp (hrep β)
      have hiff := hcmp_eq α β
      cases hbb : b.2 (α, β)
      · simp only [hbb, Bool.false_eq_true, ite_false, false_iff] at hiff ⊢; omega
      · simp only [hbb, ite_true, true_iff] at hiff ⊢; omega

private theorem config_eq_branchConfig {k : ℕ} {b : BranchIdx k} (hb : isValidBranch b)
    {P : TLDE1 k} (hP : (fun j ↦ (P j : ℝ)) ∈ diffPolyhedronReal k (branchConstraints b)) :
    IsHolonomic1 P ∧ configOf P = branchConfig b := by
  obtain ⟨hM_eq, hcmp_eq⟩ := (mem_branchConstraints_iff hb).mp hP
  have hhyp : ∀ α : Fin (k + 1), IsInHyperplaneA1 P α.1 ↔ 1 < (b.1 α).card := fun α ↦ by
    rw [isInHyperplaneA1_iff, Finset.one_lt_card_iff]
    exact ⟨fun ⟨i₁, i₂, h12, hi₁, hi₂, h1, h2⟩ ↦
        ⟨i₁, i₂, (hM_eq α i₁ hi₁).mpr h1, (hM_eq α i₂ hi₂).mpr h2, h12⟩,
      fun ⟨i₁, i₂, m1, m2, h12⟩ ↦ ⟨i₁, i₂, h12, (hb.1 α).2 i₁ m1, (hb.1 α).2 i₂ m2,
        (hM_eq α i₁ ((hb.1 α).2 i₁ m1)).mp m1, (hM_eq α i₂ ((hb.1 α).2 i₂ m2)).mp m2⟩⟩
  have hone : ∀ α : Fin (k + 1), ¬ IsInHyperplaneA1 P α.1 ↔ (b.1 α).card = 1 := fun α ↦ by
    have := Finset.one_le_card.mpr (hb.1 α).1; rw [hhyp α]; omega
  have hnotk : ¬ IsInHyperplaneA1 P k := by simpa using (hone (Fin.last k)).mpr hb.2
  refine ⟨isHolonomic1_iff_not_isInHyperplaneA1.mpr hnotk, ?_⟩
  ext pq
  · simp only [mem_configOf_low_iff, branchConfig, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hmin⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · refine Or.inl ⟨heq, (hhyp pq.1.castSucc).mp ?_⟩
        rw [heq, Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hmin
        simpa [heq] using hmin
      · obtain ⟨hnp, hnq, heq⟩ := (pair_mem_minSolSet1_iff hlt).mp hmin
        exact Or.inr ⟨hlt, (hone pq.1.castSucc).mp hnp, (hone pq.2.castSucc).mp hnq,
          (hcmp_eq pq.1.castSucc pq.2.castSucc).mpr (by simp [heq]),
          (hcmp_eq pq.2.castSucc pq.1.castSucc).mpr (by simp [heq])⟩
    · rintro (⟨heq, h2⟩ | ⟨hlt, h1, h2, hle1, hle2⟩)
      · refine ⟨heq.le, ?_⟩
        rw [heq, Set.pair_eq_singleton, singleton_mem_minSolSet1_iff]
        exact (hhyp pq.2.castSucc).mpr (by simpa [heq] using h2)
      · exact ⟨hlt.le, (pair_mem_minSolSet1_iff hlt).mpr ⟨(hone pq.1.castSucc).mpr h1,
          (hone pq.2.castSucc).mpr h2, le_antisymm
            (by simpa using (hcmp_eq pq.1.castSucc pq.2.castSucc).mp hle1)
            (by simpa using (hcmp_eq pq.2.castSucc pq.1.castSucc).mp hle2)⟩⟩
  · have hpq := hone pq.castSucc
    rw [Fin.val_castSucc] at hpq
    simp only [mem_stars_iff_of_holonomic hnotk, branchConfig, Finset.mem_filter,
      Finset.mem_univ, true_and, hcmp_eq (Fin.last k) pq.castSucc, Fin.val_last,
      Fin.val_castSucc, hpq]

/-- Theorem 3.9 (polyhedral decomposition): every `configCell k C` is the integer
trace of a finite union of `TauCeti.IsConvexPolyhedron`s defined by `x j - x l ≤ c`. -/
theorem configCell_eq_iUnion_diffPolyhedron (k : ℕ) (C : UnivariateConfig k) :
    ∃ ℐ : Finset (Finset (Fin (k + 1) × Fin (k + 1) × ℤ)),
      (∀ I ∈ ℐ, TauCeti.IsConvexPolyhedron (diffPolyhedronReal k I)) ∧
      configCell k C =
        ⋃ I ∈ ℐ, {P : TLDE1 k | (fun j ↦ (P j : ℝ)) ∈ diffPolyhedronReal k I} := by
  classical
  let B := Finset.univ.filter fun b : BranchIdx k ↦ isValidBranch b ∧ branchConfig b = C
  refine ⟨B.image branchConstraints, fun I _ ↦ isConvexPolyhedron_diffPolyhedronReal k I, ?_⟩
  ext P; simp only [mem_configCell_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_image]
  constructor
  · rintro ⟨hhol, rfl⟩
    let M : Fin (k + 1) → Finset (Fin (k + 1)) := fun α ↦
      Finset.univ.filter fun i ↦ i.1 ≤ α.1 ∧ P i + (α.1 : ℤ) - (i.1 : ℤ) = evalA1 P α.1
    let b : BranchIdx k := (M, fun ab ↦ decide (evalA1 P ab.1.1 ≤ evalA1 P ab.2.1))
    have hM_ne : ∀ α, (M α).Nonempty := fun α ↦ by
      obtain ⟨i, hi, heq⟩ := exists_evalA1_eq P α.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, heq.symm⟩⟩
    have hb : isValidBranch b := by
      refine ⟨fun α ↦ ⟨hM_ne α, fun i hi ↦ (Finset.mem_filter.mp hi).2.1⟩, ?_⟩
      have hpos := Finset.one_le_card.mpr (hM_ne (Fin.last k))
      have hle1 : ¬ 1 < (M (Fin.last k)).card := fun hgt ↦ by
        obtain ⟨i₁, i₂, m1, m2, h12⟩ := Finset.one_lt_card_iff.mp hgt
        obtain ⟨_, hi₁, he1⟩ := Finset.mem_filter.mp m1
        obtain ⟨_, hi₂, he2⟩ := Finset.mem_filter.mp m2
        exact isHolonomic1_iff_not_isInHyperplaneA1.mp hhol
          (isInHyperplaneA1_iff.mpr ⟨i₁, i₂, h12, hi₁, hi₂, he1, he2⟩)
      dsimp only [b]; omega
    have hmem : (fun j ↦ (P j : ℝ)) ∈ diffPolyhedronReal k (branchConstraints b) :=
      (mem_branchConstraints_iff hb).mpr
        ⟨fun α i hi ↦ by simp [b, M, Fin.le_def.mpr hi], fun α β ↦ by simp [b]⟩
    exact ⟨branchConstraints b, ⟨b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, hb, (config_eq_branchConfig hb hmem).2.symm⟩, rfl⟩, hmem⟩
  · rintro ⟨I, ⟨b, hbB, rfl⟩, hmem⟩
    obtain ⟨_, hb, hcfg⟩ := Finset.mem_filter.mp hbB
    obtain ⟨hhol, hcfgP⟩ := config_eq_branchConfig hb hmem
    exact ⟨hhol, hcfgP.trans hcfg⟩

/-- The decreasing polyhedral cone
`{x : Fin (k + 1) → ℝ | ∀ i : Fin k, x i.succ ≤ x i.castSucc}`. -/
@[expose]
def decreasingConeReal (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {x | ∀ i : Fin k, x i.succ ≤ x i.castSucc}

/-- Membership in `decreasingConeReal k`. -/
@[simp, grind =]
theorem mem_decreasingConeReal_iff {k : ℕ} {x : Fin (k + 1) → ℝ} :
    x ∈ decreasingConeReal k ↔ ∀ i : Fin k, x i.succ ≤ x i.castSucc := Iff.rfl

/-- `decreasingConeReal k` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_decreasingConeReal (k : ℕ) :
    TauCeti.IsConvexPolyhedron (decreasingConeReal k) := by
  let I : Finset (Fin (k + 1) × Fin (k + 1) × ℤ) :=
    Finset.univ.image fun i : Fin k ↦ (i.succ, i.castSucc, 0)
  have heq : decreasingConeReal k = diffPolyhedronReal k I := by
    ext x
    simp only [mem_decreasingConeReal_iff, mem_diffPolyhedronReal_iff, I, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact forall_congr' fun _ ↦ by simp
  rw [heq]; exact isConvexPolyhedron_diffPolyhedronReal k I

/-- The interior of `decreasingConeReal k` in `ℝ^{k+1}` is nonempty. -/
theorem interior_decreasingConeReal_nonempty (k : ℕ) :
    (interior (decreasingConeReal k)).Nonempty := by
  let U : Set (Fin (k + 1) → ℝ) := {x | ∀ i : Fin k, x i.succ < x i.castSucc}
  have hU_open : IsOpen U := by
    have : U = ⋂ i : Fin k, {x : Fin (k + 1) → ℝ | x i.succ < x i.castSucc} := by ext x; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_apply i.succ) (continuous_apply i.castSucc)
  have hU_sub : U ⊆ decreasingConeReal k := fun _ hx i ↦ (hx i).le
  refine ⟨fun i : Fin (k + 1) ↦ -(i.1 : ℝ),
    interior_maximal hU_sub hU_open fun i ↦ ?_⟩
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; linarith

/-- Theorem 3.9 (full dimension): `decreasingConeReal k` has full affine dimension
`k + 1`. -/
theorem finrank_affineSpan_decreasingConeReal (k : ℕ) :
    Module.finrank ℝ (affineSpan ℝ (decreasingConeReal k)).direction = k + 1 := by
  have hopen := isOpen_interior.affineSpan_eq_top (interior_decreasingConeReal_nonempty k)
  have htop : affineSpan ℝ (decreasingConeReal k) = ⊤ :=
    top_le_iff.mp (hopen.symm.le.trans (affineSpan_mono ℝ interior_subset))
  rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_pi]; simp

private theorem antitone_of_succ_le {k : ℕ} {P : TLDE1 k}
    (h : ∀ i : Fin k, P i.succ ≤ P i.castSucc) : Antitone P := by
  intro a b hab
  induction b using Fin.induction with
  | zero => exact (le_antisymm hab (Fin.zero_le a)) ▸ le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (h j) (ih (Fin.le_castSucc_iff.mpr hlt))

private theorem strictAnti_of_succ_lt {k : ℕ} {P : TLDE1 k}
    (h : ∀ i : Fin k, P i.succ < P i.castSucc) : StrictAnti P := by
  intro a b hab
  induction b using Fin.induction with
  | zero => exact absurd hab (not_lt.mpr (Fin.zero_le a))
  | succ j ih =>
    rcases eq_or_lt_of_le (Fin.le_castSucc_iff.mpr hab) with rfl | hlt
    · exact h j
    · exact lt_trans (h j) (ih hlt)

/-- If `P : TLDE1 k` is antitone, then `evalA1 P α = P α` and `P` does not lie in `V(A_α)`. -/
theorem evalA1_of_antitone {k : ℕ} {P : TLDE1 k} (hanti : Antitone P) (α : Fin (k + 1)) :
    evalA1 P α.1 = P α ∧ ¬ IsInHyperplaneA1 P α.1 := by
  have heq : evalA1 P α.1 = P α := le_antisymm (by simpa using evalA1_le P α le_rfl)
    (le_evalA1_iff.mpr fun i hi ↦ by have := hanti (Fin.le_iff_val_le_val.mpr hi); omega)
  refine ⟨heq, fun hhyp ↦ ?_⟩
  obtain ⟨i₁, i₂, h12, hi₁, hi₂, h1, h2⟩ := isInHyperplaneA1_iff.mp hhyp
  rw [heq] at h1 h2
  have := hanti (Fin.le_iff_val_le_val.mpr hi₁); have := hanti (Fin.le_iff_val_le_val.mpr hi₂)
  exact h12 (Fin.ext (by omega))

/-- Eq. (11) in Theorem 3.9: if `a₀ ≥ a₁ ≥ ⋯ ≥ a_k`, then for each
`j < k`, `q_j = (a_j - a_k + k).toNat ≥ k` and `{j, q_j} ∈ minSolSet1 P`. -/
theorem mem_minSolSet1_of_antitone {k : ℕ} {P : TLDE1 k}
    (h : ∀ i : Fin k, P i.succ ≤ P i.castSucc) (j : Fin k) :
    k ≤ (P j.castSucc - P (Fin.last k) + k).toNat ∧
      ({j.1, (P j.castSucc - P (Fin.last k) + k).toNat} : Set ℕ) ∈ minSolSet1 P := by
  have hanti := antitone_of_succ_le h
  have hle_jk : P (Fin.last k) ≤ P j.castSucc :=
    hanti (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt j.2))
  let q : ℕ := (P j.castSucc - P (Fin.last k) + k).toNat
  have hkq : k ≤ q := by omega
  refine ⟨hkq, (pair_mem_minSolSet1_iff (lt_of_lt_of_le j.2 hkq)).mpr
    ⟨(evalA1_of_antitone hanti j.castSucc).2, ?_, ?_⟩⟩
  · rw [isInHyperplaneA1_iff_of_ge hkq]; exact (evalA1_of_antitone hanti (Fin.last k)).2
  · have hj := (evalA1_of_antitone hanti j.castSucc).1
    have hk := (evalA1_of_antitone hanti (Fin.last k)).1
    simp only [Fin.val_castSucc, Fin.val_last] at hj hk
    rw [evalA1_eq_add_sub_of_ge P hkq, hj, hk]; omega

/-- Theorem 3.9: every integer point `P` with `a₀ > a₁ > ⋯ > a_k` lies in
`configCell k (canonicalConfig k)`. -/
theorem mem_configCell_canonicalConfig_of_strictAnti {k : ℕ} {P : TLDE1 k}
    (h : ∀ i : Fin k, P i.succ < P i.castSucc) : P ∈ configCell k (canonicalConfig k) := by
  have hle : ∀ i : Fin k, P i.succ ≤ P i.castSucc := fun i ↦ (h i).le
  have hanti := antitone_of_succ_le hle
  have hsanti := strictAnti_of_succ_lt h
  rw [mem_configCell_iff, isHolonomic1_iff_not_isInHyperplaneA1]
  refine ⟨by simpa using (evalA1_of_antitone hanti (Fin.last k)).2, ?_⟩
  ext pq
  · simp only [mem_configOf_low_iff, canonicalConfig_low, Finset.notMem_empty, iff_false, not_and]
    intro hle_pq hmin
    rcases eq_or_lt_of_le hle_pq with heq | hlt
    · rw [heq, Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hmin
      exact (evalA1_of_antitone hanti pq.2.castSucc).2 hmin
    · have heq_A := ((pair_mem_minSolSet1_iff hlt).mp hmin).2.2
      have h1 := (evalA1_of_antitone hanti pq.1.castSucc).1
      have h2 := (evalA1_of_antitone hanti pq.2.castSucc).1
      simp only [Fin.val_castSucc] at h1 h2; rw [h1, h2] at heq_A
      exact (hsanti (Fin.lt_def.mpr hlt)).ne' heq_A
  · simp only [mem_configOf_stars_iff, canonicalConfig_stars, Finset.mem_univ, iff_true]
    exact ⟨_, (mem_minSolSet1_of_antitone hle pq).1, (mem_minSolSet1_of_antitone hle pq).2⟩

/-- Theorem 3.9 (full dimension of $U_{C_0}$): the real embedding of
`configCell k (canonicalConfig k)` in `ℝ^{k+1}` has full affine dimension `k + 1`. -/
theorem finrank_affineSpan_configCell_canonicalConfig (k : ℕ) :
    Module.finrank ℝ
      (affineSpan ℝ ((fun P : TLDE1 k ↦ fun j : Fin (k + 1) ↦ (P j : ℝ)) ''
        configCell k (canonicalConfig k))).direction = k + 1 := by
  let emb : TLDE1 k → (Fin (k + 1) → ℝ) := fun P j ↦ (P j : ℝ)
  let P₀ : TLDE1 k := fun j ↦ -(2 * (j.1 : ℤ))
  let Pm : Fin (k + 1) → TLDE1 k := fun m j ↦ P₀ j + if j = m then 1 else 0
  have hP₀ : P₀ ∈ configCell k (canonicalConfig k) :=
    mem_configCell_canonicalConfig_of_strictAnti fun i ↦ by
      simp only [P₀, Fin.val_succ, Fin.val_castSucc]; omega
  have hPm : ∀ m : Fin (k + 1), Pm m ∈ configCell k (canonicalConfig k) := fun m ↦
    mem_configCell_canonicalConfig_of_strictAnti fun i ↦ by
      simp only [Pm, P₀, Fin.val_succ, Fin.val_castSucc]
      split_ifs with h1 h2 <;> omega
  have hdir_top : (affineSpan ℝ (emb '' configCell k (canonicalConfig k))).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbasis : ∀ m : Fin (k + 1), Pi.single m (1 : ℝ) ∈
        (affineSpan ℝ (emb '' configCell k (canonicalConfig k))).direction := fun m ↦ by
      have hsub : emb (Pm m) -ᵥ emb P₀ = Pi.single m (1 : ℝ) := by
        ext j
        by_cases hjm : j = m
        · subst hjm; simp [emb, Pm, P₀]
        · simp [emb, Pm, P₀, hjm]
      rw [← hsub]
      exact AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ ⟨Pm m, hPm m, rfl⟩)
        (subset_affineSpan ℝ _ ⟨P₀, hP₀, rfl⟩)
    have hv : v = ∑ m : Fin (k + 1), v m • Pi.single m (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hbasis m)
  rw [hdir_top, finrank_top, Module.finrank_pi]; simp

/-- Theorem 3.9 (codimension ≥ 1): if `C.low.Nonempty`, then `configCell k C` is
contained in a finite union of proper affine hyperplanes `{P | P i₁ - P i₂ = c}` (`i₁ ≠ i₂`). -/
theorem configCell_subset_iUnion_hyperplanes_of_low_nonempty {k : ℕ} {C : UnivariateConfig k}
    (hne : C.low.Nonempty) :
    ∃ H : Finset (Fin (k + 1) × Fin (k + 1) × ℤ),
      (∀ h ∈ H, h.1 ≠ h.2.1) ∧
      configCell k C ⊆ ⋃ h ∈ H, {P : TLDE1 k | P h.1 - P h.2.1 = h.2.2} := by
  obtain ⟨⟨p, q⟩, hpq⟩ := hne
  let H : Finset (Fin (k + 1) × Fin (k + 1) × ℤ) :=
    (Finset.univ.filter fun ij : Fin (k + 1) × Fin (k + 1) ↦ ij.1 ≠ ij.2).image fun ij ↦
      (ij.1, ij.2, ((q.1 : ℤ) - (ij.2.1 : ℤ)) - ((p.1 : ℤ) - (ij.1.1 : ℤ)))
  refine ⟨H, fun h hh ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨_, hij, rfl⟩ := Finset.mem_image.mp hh; exact (Finset.mem_filter.mp hij).2
  · obtain ⟨hle, hmin⟩ := mem_configOf_low_iff.mp (hP.2.symm ▸ hpq : (p, q) ∈ (configOf P).low)
    dsimp only at hle hmin; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff, isInHyperplaneA1_iff] at hmin
      obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := hmin
      exact ⟨(i₁, i₂, _), Finset.mem_image.mpr
        ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩, rfl⟩, by dsimp only; omega⟩
    · have heq := ((pair_mem_minSolSet1_iff hlt).mp hmin).2.2
      obtain ⟨i₁, _, h1⟩ := exists_evalA1_eq P p.1; obtain ⟨i₂, _, h2⟩ := exists_evalA1_eq P q.1
      have h12 : i₁ ≠ i₂ := fun heqi ↦ by subst heqi; have : p.1 < q.1 := hlt; omega
      exact ⟨(i₁, i₂, _), Finset.mem_image.mpr
        ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩, rfl⟩, by dsimp only; omega⟩

end ConfigurationsAndPolyhedra

/-! ### Regularity and the tropical discriminant (Proposition 3.13) -/

section RegularityAndDiscriminant

/-- Proposition 3.13: `P` is regular iff every minimal solution has the form
`{p, q}` with `p < k ≤ q`. -/
theorem isRegular1_iff_minSolSet1 {k : ℕ} {P : TLDE1 k} :
    IsRegular1 P ↔ ∀ S ∈ minSolSet1 P, ∃ p q : ℕ, p < k ∧ k ≤ q ∧ S = {p, q} := by
  rw [isRegular1_iff]
  constructor
  · rintro ⟨hnohyp, hinj⟩ S hS
    have hfin : S ∈ finPart1 P := mem_finPart1_iff.mpr ⟨hS, fun hord ↦ by
      have hmem : S ∈ highPart1 P := mem_highPart1_iff.mpr ⟨hS, hord⟩
      rw [highPart1_eq_empty_of_not_mem_singSet1 (hnohyp (Fin.last k))] at hmem; exact hmem⟩
    obtain ⟨p, q, rfl, ⟨hpq, hqk⟩ | ⟨_, hpk, hkq, _⟩⟩ := mem_finPart1_cases hfin
    · rcases eq_or_lt_of_le hpq with rfl | hlt
      · rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hS
        exact absurd hS (hnohyp ⟨p, Nat.lt_succ_of_lt hqk⟩)
      · have heq := ((pair_mem_minSolSet1_iff hlt).mp hS).2.2
        have := congrArg Fin.val (hinj (a₁ := ⟨p, lt_trans hlt hqk⟩) (a₂ := ⟨q, hqk⟩) heq)
        dsimp only at this; omega
    · exact ⟨p, q, hpk, hkq, rfl⟩
  · intro hall
    have hnohyp : ∀ j : Fin (k + 1), ¬ IsInHyperplaneA1 P j.1 := fun j hj ↦ by
      obtain ⟨p, q, hpk, hkq, heq⟩ := hall {j.1} (singleton_mem_minSolSet1_iff.mpr hj)
      have hp : p ∈ ({j.1} : Set ℕ) := heq ▸ Set.mem_insert p {q}
      have hq : q ∈ ({j.1} : Set ℕ) := heq ▸ Set.mem_insert_of_mem p rfl
      simp only [Set.mem_singleton_iff] at hp hq; omega
    refine ⟨hnohyp, fun p q heq ↦ ?_⟩
    by_contra hne
    wlog hlt : p.1 < q.1 generalizing p q
    · exact this q p heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hne (Fin.ext h.symm)))
    have hmin : ({p.1, q.1} : Set ℕ) ∈ minSolSet1 P :=
      (pair_mem_minSolSet1_iff hlt).mpr ⟨hnohyp p.castSucc, hnohyp q.castSucc, heq⟩
    obtain ⟨p', q', _, hkq', hpair⟩ := hall _ hmin
    have hq' : q' ∈ ({p.1, q.1} : Set ℕ) := hpair ▸ Set.mem_insert_of_mem p' rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq'
    have := p.2; have := q.2; omega

/-- Every regular univariate TLDE `P : TLDE1 k` has at most `k` minimal solutions. -/
theorem ncard_minSolSet1_le_of_isRegular1 {k : ℕ} {P : TLDE1 k} (hreg : IsRegular1 P) :
    (minSolSet1 P).Finite ∧ (minSolSet1 P).ncard ≤ k := by
  let f : Fin k → Set ℕ := fun p ↦ {p.1, (evalA1 P p.1 - evalA1 P k + k).toNat}
  have hsub : minSolSet1 P ⊆ f '' (Set.univ : Set (Fin k)) := fun S hS ↦ by
    obtain ⟨p, q, hpk, hkq, rfl⟩ := isRegular1_iff_minSolSet1.mp hreg S hS
    have heq := ((pair_mem_minSolSet1_iff (lt_of_lt_of_le hpk hkq)).mp hS).2.2
    rw [evalA1_eq_add_sub_of_ge P hkq] at heq
    have hqeq : (evalA1 P p - evalA1 P k + k).toNat = q := by omega
    exact ⟨⟨p, hpk⟩, Set.mem_univ _, by simp only [f, hqeq]⟩
  have hfin_img : (f '' (Set.univ : Set (Fin k))).Finite := (Set.toFinite Set.univ).image f
  refine ⟨hfin_img.subset hsub, ?_⟩
  calc (minSolSet1 P).ncard
      ≤ (f '' (Set.univ : Set (Fin k))).ncard := Set.ncard_le_ncard hsub hfin_img
    _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_image_le (Set.toFinite Set.univ)
    _ = k := by simp

/-- The tropical discriminant $\Delta(k) \cap \mathbb{Z}^{k+1}$
(Remark 3.14). -/
@[expose]
def tropicalDiscriminant1 (k : ℕ) : Set (TLDE1 k) :=
  (⋃ j : Fin (k + 1), {P : TLDE1 k | IsInHyperplaneA1 P j.1}) ∪
    {P : TLDE1 k | WeaklyVanishes (Finset.univ : Finset (Fin k))
      (fun j : Fin k ↦ ((evalA1 P j.1 : ℤ) : WithTop ℤ))}

/-- Membership characterization of `tropicalDiscriminant1 k`. -/
theorem mem_tropicalDiscriminant1_iff {k : ℕ} {P : TLDE1 k} :
    P ∈ tropicalDiscriminant1 k ↔
      (∃ j : Fin (k + 1), IsInHyperplaneA1 P j.1) ∨
        ∃ p q : Fin k, p < q ∧ evalA1 P p.1 = evalA1 P q.1 := by
  simp only [tropicalDiscriminant1, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    weaklyVanishes_def, Finset.mem_univ, true_and, ne_eq, WithTop.coe_ne_top,
    not_false_eq_true, WithTop.coe_eq_coe]
  refine or_congr_right ⟨fun ⟨p, q, hne, heq⟩ ↦ ?_, fun ⟨p, q, hlt, heq⟩ ↦ ⟨p, q, hlt.ne, heq⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨p, q, hlt, heq⟩
  · exact ⟨q, p, hgt, heq.symm⟩

/-- Remark 3.14: `P` is not regular iff `P ∈ tropicalDiscriminant1 k`. -/
theorem not_isRegular1_iff_mem_tropicalDiscriminant1 {k : ℕ} {P : TLDE1 k} :
    ¬ IsRegular1 P ↔ P ∈ tropicalDiscriminant1 k := by
  rw [isRegular1_iff, mem_tropicalDiscriminant1_iff, not_and_or, not_forall]
  refine or_congr (by simp) ⟨fun h ↦ ?_, fun ⟨p, q, hlt, heq⟩ hinj ↦ hlt.ne (hinj heq)⟩
  unfold Function.Injective at h; push Not at h
  obtain ⟨p, q, heq, hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨p, q, hlt, heq⟩
  · exact ⟨q, p, hgt, heq.symm⟩

end RegularityAndDiscriminant

end Papers.arxiv_2503_23703
