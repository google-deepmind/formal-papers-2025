module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Pilar Páez-Guillán, Andrés
   Pérez-Rodríguez, "On the subalgebra lattice of solvable evolution algebras",
   arXiv:2502.05619, https://arxiv.org/abs/2502.05619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05619.SolvableModularity

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Derived Series and Basis Normalization Criteria for Solvable Evolution Algebras

Formalization of Lemma 6.4, Lemma 6.5, and
basis-preserving sign normalization for solvable evolution algebras of maximum index of solvability
in Section 6 of Ladra, Páez-Guillán, and Pérez-Rodríguez,
*On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-- Antitonicity of the derived series (`m ≤ k → A^{(k+1)} ≤ A^{(m+1)}`). -/
theorem derivedSeries_antitone_crit {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {m k : ℕ} (hmk : m ≤ k) :
    derivedSeries K A k ≤ derivedSeries K A m := by
  have hstep : ∀ d : ℕ, derivedSeries K A (d + 1) ≤ derivedSeries K A d := fun d ↦ by
    induction d with
    | zero => simp [derivedSeries_succ, derivedSeries_zero]
    | succ d ih =>
      rw [derivedSeries_succ (R := K) (A := A) (d + 1), derivedSeries_succ (R := K) (A := A) d]
      exact mulSubmodule_mono ih ih
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction r with
  | zero => exact le_rfl
  | succ r ihr => exact le_trans (hstep _) (ihr (by omega))

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
theorem finsupp_finset_sum_apply_crit {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi => simp [Finset.sum_insert hi]

/-! ### 1. Quotient of a solvable algebra by a derived ideal
    (`Lemma 6.4`) -/

section Lemma64

theorem derivedSeries_idealQuotient_eq_map {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) (k : ℕ) :
    derivedSeries K (IdealQuotient hI) k =
      (derivedSeries K A k).map (idealQuotientMk hI : A →ₗ[K] IdealQuotient hI) := by
  let π := idealQuotientMk hI
  let f : A →ₗ[K] IdealQuotient hI := π
  induction k with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero, Submodule.map_top, eq_comm,
      LinearMap.range_eq_top]
    exact idealQuotientMk_surjective hI
  | succ k ih =>
    rw [derivedSeries_succ, derivedSeries_succ, ih]
    refine le_antisymm (mulSubmodule_le_iff.mpr ?_) (Submodule.map_le_iff_le_comap.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change π x * π y ∈ (mulSubmodule K (derivedSeries K A k) (derivedSeries K A k)).map f
      rw [← map_mul π]
      exact Submodule.mem_map.mpr ⟨x * y, mul_mem_mulSubmodule hx hy, rfl⟩
    · rw [mulSubmodule_le_iff]
      intro x hx y hy
      rw [Submodule.mem_comap]
      change π (x * y) ∈
        mulSubmodule K ((derivedSeries K A k).map f) ((derivedSeries K A k).map f)
      rw [map_mul π]
      exact mul_mem_mulSubmodule (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
        (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)

/-- **Lemma 6.4**: if `A` is a solvable algebra over a field `K` of
solvability index `n`, `1 ≤ m`, `m < n`, and `A^{(m)}` (`derivedSeries K A (m - 1)`) is a
two-sided ideal, then `A / A^{(m)}` is solvable of index `m` (and is an evolution algebra whenever
`A` is). -/
theorem isSolvableOfIndex_idealQuotient_derivedSeries
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {n m : ℕ} (hsolv : IsSolvableOfIndex K A n) (hm1 : 1 ≤ m) (hmn : m < n)
    (hI : IsTwoSidedIdealSubmodule K (derivedSeries K A (m - 1))) :
    (IsEvolutionAlgebra K A → IsEvolutionAlgebra K (IdealQuotient hI)) ∧
    IsSolvableOfIndex K (IdealQuotient hI) m := by
  refine ⟨fun hEvo ↦ isEvolutionAlgebra_idealQuotient hEvo hI, hm1, ?_, ?_⟩
  · rw [derivedSeries_idealQuotient_eq_map hI (m - 1), eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot]
    exact (idealQuotientMk_eq_zero_iff hI x).mpr hx
  · intro hm2 hbot
    rw [derivedSeries_idealQuotient_eq_map hI (m - 2)] at hbot
    have hle : derivedSeries K A (m - 2) ≤ derivedSeries K A (m - 1) := by
      intro x hx
      have h0 : idealQuotientMk hI x = 0 := by
        have hm := hbot ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
        rwa [Submodule.mem_bot] at hm
      exact (idealQuotientMk_eq_zero_iff hI x).mp h0
    have heq_step : derivedSeries K A ((m - 2) + 1) = derivedSeries K A (m - 2) := by
      refine le_antisymm ?_ (by rwa [show m - 2 + 1 = m - 1 by omega])
      exact derivedSeries_antitone_crit (by omega : m - 2 ≤ m - 2 + 1)
    have hconst :
        ∀ d : ℕ, derivedSeries K A ((m - 2) + d) = derivedSeries K A (m - 2) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show (m - 2) + (d + 1) = ((m - 2) + d) + 1 by omega, derivedSeries_succ, ih,
          ← derivedSeries_succ, heq_step]
    have hprev_bot : derivedSeries K A (n - 2) = ⊥ := by
      have h1 := hconst ((n - 1) - (m - 2))
      have h2 := hconst ((n - 2) - (m - 2))
      rw [show (m - 2) + ((n - 1) - (m - 2)) = n - 1 by omega, hsolv.2.1] at h1
      rw [show (m - 2) + ((n - 2) - (m - 2)) = n - 2 by omega] at h2
      exact h2.trans h1.symm
    exact hsolv.2.2 (by omega) hprev_bot

end Lemma64

/-! ### 2. Annihilator of a nonzero absolute nilpotent element
    (`Lemma 6.5`) -/

private theorem finset_univ_erase_last {n : ℕ} (hn : 1 ≤ n) :
    Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) =
      Finset.univ.image (fun j : Fin (n - 1) ↦ (⟨j.val, by omega⟩ : Fin n)) := by
  ext k; simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true,
    Finset.mem_image]
  exact ⟨fun hk ↦ ⟨⟨k.val, by omega⟩, trivial, rfl⟩, fun ⟨j, _, hj⟩ ↦ by omega⟩

section Lemma65

private theorem lemma65_sqOther_li_and_hu_rel
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : b ⟨n - 1, by omega⟩ * b ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩))
    {u : A} (husq : u * u = 0) :
    let sqOther : Fin (n - 1) → A := fun j ↦ b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩
    LinearIndependent K sqOther ∧
      ∀ j : Fin (n - 1),
        (b.repr u ⟨j.val, by omega⟩) ^ 2 -
          (if j.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 else 0) = 0 := by
  intro sqOther
  have hfin_eq : Module.finrank K A = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hcodim : Module.finrank K (squareSubmodule K A) + 1 = n := by
    have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
      (IsEvolutionAlgebra.of_basis b hb) hsolv (by omega)).mp hmax
    omega
  have hsq_span : squareSubmodule K A = Submodule.span K (Set.range sqOther) := by
    rw [squareSubmodule_eq_span_mul_self b hb]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases hlast : k.val = n - 1
      · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hlast, hsq_last]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩)
      · exact Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩
  have hsq_li : LinearIndependent K sqOther :=
    linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Fintype.card_fin, Set.finrank, ← hsq_span]; omega)
  refine ⟨hsq_li, ?_⟩
  have h0 : ∑ j : Fin (n - 1),
      ((b.repr u ⟨j.val, by omega⟩) ^ 2 -
        (if j.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 else 0)) • sqOther j = 0 := by
    rw [← husq, hb.mul_eq_sum_repr]
    have hsupp : (∑ i ∈ (b.repr u).support, (b.repr u i * b.repr u i) • (b i * b i)) =
        ∑ i : Fin n, (b.repr u i * b.repr u i) • (b i * b i) :=
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hni ↦ by
        simp [Finsupp.notMem_support_iff.mp hni]
    rw [hsupp, ← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
      hsq_last, smul_neg, Finset.smul_sum,
      finset_univ_erase_last hn, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this))]
    have hm_sum : ∑ i : Fin m,
        ((b.repr u ⟨n - 1, by omega⟩ * b.repr u ⟨n - 1, by omega⟩) •
          (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩)) =
        ∑ j : Fin (n - 1),
          (if j.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 else 0) • sqOther j := by
      rw [← Finset.sum_subset
        (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simpa using this))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt, sq, sqOther]
      · intro j _ hnj
        have hnot : ¬ (j.val < m) := fun hlt ↦
          hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
    rw [hm_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sub_smul, sq]; rfl
  exact Fintype.linearIndependent_iff.mp hsq_li _ h0

/-- Disproof of the literal `Lemma 6.5` spanning claim
`ann_E(u) = span{u, e_{m+1}, ..., e_n}` (`main.tex:779-781`): whenever `1 ≤ m ≤ n - 1`,
for every absolute nilpotent `u` (`u * u = 0`) the literal span fails to equal `{x : A | x * u = 0}`
(at `u = 0` it omits `b ⟨0, _⟩`; at `u ≠ 0` it contains `b ⟨n - 1, _⟩` yet `b ⟨n - 1, _⟩ * u ≠ 0`).
Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem annihilator_literal_span_ne_of_pos_m
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n - 1)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : b ⟨n - 1, by omega⟩ * b ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩))
    {u : A} (husq : u * u = 0) :
    {x : A | x * u = 0} ≠
      (Submodule.span K (insert u
        ((fun j : Fin (n - m) ↦ b ⟨m + j.val, by omega⟩) '' Set.univ)) : Set A) := by
  intro heq
  obtain ⟨hsq_li, hu_rel⟩ :=
    lemma65_sqOther_li_and_hu_rel (by omega) hm b hb hsolv hmax hsq_last husq
  by_cases hu0 : u = 0
  · have hmem : b ⟨0, by omega⟩ ∈
        (Submodule.span K (insert u
          ((fun j : Fin (n - m) ↦ b ⟨m + j.val, by omega⟩) '' Set.univ)) : Set A) := by
      rw [← heq]; change b ⟨0, by omega⟩ * u = 0; rw [hu0, mul_zero]
    have hker : Submodule.span K (insert u
        ((fun j : Fin (n - m) ↦ b ⟨m + j.val, by omega⟩) '' Set.univ)) ≤
        LinearMap.ker (b.coord ⟨0, by omega⟩) := by
      refine Submodule.span_le.mpr ?_
      rintro _ (rfl | ⟨j, _, rfl⟩)
      · simp [hu0]
      · rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h0 := hker hmem
    simp [LinearMap.mem_ker, b.coord_apply, b.repr_self] at h0
  · have hcu_ne : b.repr u ⟨n - 1, by omega⟩ ≠ 0 := by
      intro h0; refine hu0 (b.repr.injective ?_); ext k; rw [map_zero, Finsupp.zero_apply]
      by_cases hk : k.val = n - 1
      · exact (Fin.ext hk : k = ⟨n - 1, by omega⟩) ▸ h0
      · have hrel := hu_rel ⟨k.val, by omega⟩
        have hsq0 : (b.repr u ⟨k.val, by omega⟩) ^ 2 = 0 := by
          change _ - (if k.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 else 0) = 0 at hrel
          simpa [h0] using hrel
        exact mul_self_eq_zero.mp (sq (b.repr u ⟨k.val, by omega⟩) ▸ hsq0)
    have hlast_in : b ⟨n - 1, by omega⟩ ∈
        (Submodule.span K (insert u
          ((fun j : Fin (n - m) ↦ b ⟨m + j.val, by omega⟩) '' Set.univ)) : Set A) :=
      Submodule.subset_span (Set.mem_insert_of_mem _
        ⟨⟨n - 1 - m, by omega⟩, Set.mem_univ _,
          congrArg b (Fin.ext (by dsimp; omega))⟩)
    rw [← heq] at hlast_in
    change b ⟨n - 1, by omega⟩ * u = 0 at hlast_in
    rw [hb.comm, hb.mul_basis_eq_smul_mul_self u ⟨n - 1, by omega⟩] at hlast_in
    have hlast_sq : b ⟨n - 1, by omega⟩ * b ⟨n - 1, by omega⟩ = 0 :=
      (smul_eq_zero.mp hlast_in).resolve_left hcu_ne
    rw [hsq_last, neg_eq_zero] at hlast_sq
    have hsum0 : ∑ j : Fin (n - 1),
        (if j.val < m then (1 : K) else 0) • (b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) = 0 := by
      rw [← Finset.sum_subset
        (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simpa using this))]
        simpa [one_smul] using hlast_sq
      · intro j _ hnj
        have hnot : ¬ (j.val < m) := fun hlt ↦
          hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
    have h10 := Fintype.linearIndependent_iff.mp hsq_li _ hsum0 ⟨0, by omega⟩
    simp at h10; omega

/-- Concrete counterexample to literal `Lemma 6.5` (`\label{lem:ann}`, `main.tex:779-781`) over any
field `K`, on `OfMatrix (maxIndexTwoDimMatrix K)` (`n = 2`, `m = 1`, `e₁² = -e₀²`,
`u = e₀ + e₁`): all standing hypotheses hold and `u ≠ 0`, `u * u = 0`, yet
`{x | x * u = 0} ≠ span_K {u, e₁}`. Verified under standard Lean axioms. -/
theorem lemma65_literal_counterexample (K : Type*) [Field K] :
    let A := OfMatrix (maxIndexTwoDimMatrix K)
    let b := stdBasis (maxIndexTwoDimMatrix K)
    let u := b 0 + b 1
    IsEvolutionAlgebra K A ∧
    IsSolvable K A ∧
    HasMaxSolvabilityIndex K A ∧
    b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -∑ i : Fin 1, b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ ∧
    u ≠ 0 ∧ u * u = 0 ∧
    {x : A | x * u = 0} ≠
      (Submodule.span K (insert u
        ((fun j : Fin (2 - 1) ↦ b ⟨1 + j.val, by omega⟩) '' Set.univ)) : Set A) := by
  intro A b u
  have : FiniteDimensional K A := Module.Finite.equiv (ofMatrixEquiv _).symm
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis _
  have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b hb
  have hb0 : b 0 * b 0 = u := ofMatrix_ext fun j ↦ by
    dsimp only [b, u]
    rw [stdBasis_mul_self, maxIndexTwoDimMatrix_apply, ofMatrix_add_apply, stdBasis_apply,
      stdBasis_apply]
    fin_cases j <;> simp
  have hb1 : b 1 * b 1 = -u := ofMatrix_ext fun j ↦ by
    dsimp only [b, u]
    rw [stdBasis_mul_self, maxIndexTwoDimMatrix_apply, ofMatrix_neg_apply, ofMatrix_add_apply,
      stdBasis_apply, stdBasis_apply]
    fin_cases j <;> simp
  have h01 : b 0 * b 1 = 0 := hb 0 1 (by decide)
  have h10 : b 1 * b 0 = 0 := hb 1 0 (by decide)
  have hu0 : u ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : A ↦ b.repr x 0) h
    simp [u, b.repr_self] at h0
  have husq : u * u = 0 := by
    dsimp [u]; rw [add_mul, mul_add, mul_add, hb0, hb1, h01, h10]; abel
  have hsq_eq : squareSubmodule K A = Submodule.span K {u} := by
    rw [squareSubmodule_eq_span_mul_self b hb]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; dsimp only
      rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
      · change b 0 * b 0 ∈ _; rw [hb0]; exact Submodule.subset_span rfl
      · change b 1 * b 1 ∈ _; rw [hb1]; exact Submodule.neg_mem _ (Submodule.subset_span rfl)
    · rintro _ rfl; rw [← hb0]; exact Submodule.subset_span ⟨0, rfl⟩
  have hder2 : derivedSeries K A 2 = ⊥ := by
    rw [derivedSeries_succ, derivedSeries_one, hsq_eq, eq_bot_iff, mulSubmodule_le_iff]
    intro _ hx _ hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨β, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, husq, smul_zero, smul_zero, Submodule.mem_bot]
  have hsolv : IsSolvable K A := ⟨2, hder2⟩
  have hdim : Module.finrank K A = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hmax : HasMaxSolvabilityIndex K A := by
    rw [hasMaxSolvabilityIndex_def, hdim, show (2 : ℕ) + 1 = 3 from rfl, isSolvableOfIndex_iff]
    refine ⟨by omega, hder2, fun _ hbot ↦ hu0 ?_⟩
    rw [show (3 : ℕ) - 2 = 1 from rfl, derivedSeries_one, hsq_eq] at hbot
    exact (Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span rfl)
  have hsq_last : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ =
      -∑ i : Fin 1, b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ := by
    rw [Fin.sum_univ_one]; change b 1 * b 1 = -(b 0 * b 0); rw [hb0, hb1]
  exact ⟨hEvo, hsolv, hmax, hsq_last, hu0, husq,
    annihilator_literal_span_ne_of_pos_m (by omega) (by omega) b hb hsolv hmax hsq_last husq⟩

/-- **Lemma 6.5 (`\label{lem:ann}`, repaired)**: in an `n`-dimensional (`1 ≤ n`) solvable
evolution algebra `A` over a field `K` (`ringChar K ≠ 2`) with maximum index of solvability,
natural basis `b : Module.Basis (Fin n) K A`, and `m ≤ n - 1` such that
`b ⟨n - 1, _⟩² = - ∑ i : Fin m, b ⟨i, _⟩²`, for any nonzero absolute nilpotent element `u`
(`u ≠ 0` and `u * u = 0`), the left annihilator `{x : A | x * u = 0}` equals
`span_K ({u} ∪ {b ⟨m + j, _⟩ | j : Fin (n - 1 - m)})` (excluding `b ⟨n - 1, _⟩` and requiring
`u ≠ 0`; see `annihilator_literal_span_ne_of_pos_m` for the disproof of the literal text). -/
theorem annihilator_element_eq_span_of_hasMaxSolvabilityIndex
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : b ⟨n - 1, by omega⟩ * b ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩))
    {u : A} (hu0 : u ≠ 0) (husq : u * u = 0) :
    {x : A | x * u = 0} =
      (Submodule.span K (insert u
        ((fun j : Fin (n - 1 - m) ↦ b ⟨m + j.val, by omega⟩) '' Set.univ)) : Set A) := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let sqOther : Fin (n - 1) → A := fun j ↦ b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩
  obtain ⟨hsq_li, hu_rel⟩ :=
    lemma65_sqOther_li_and_hu_rel hn hm b hb hsolv hmax hsq_last husq
  let cu := b.repr u ⟨n - 1, by omega⟩
  have hcu_ne : cu ≠ 0 := by
    intro h0; refine hu0 (b.repr.injective ?_); ext k; rw [map_zero, Finsupp.zero_apply]
    by_cases hk : k.val = n - 1
    · exact (Fin.ext hk : k = ⟨n - 1, by omega⟩) ▸ h0
    · have hrel := hu_rel ⟨k.val, by omega⟩
      have hsq0 : (b.repr u ⟨k.val, by omega⟩) ^ 2 = 0 := by
        change _ - (if k.val < m then cu ^ 2 else 0) = 0 at hrel
        simpa [h0] using hrel
      exact mul_self_eq_zero.mp (sq (b.repr u ⟨k.val, by omega⟩) ▸ hsq0)
  have hu_mid_zero : ∀ j : Fin (n - 1 - m), b.repr u ⟨m + j.val, by omega⟩ = 0 := by
    intro j
    have hrel := hu_rel ⟨m + j.val, by omega⟩
    simp only [show ¬ (m + j.val < m) by omega, ↓reduceIte, sub_zero] at hrel
    exact mul_self_eq_zero.mp (sq (b.repr u ⟨m + j.val, by omega⟩) ▸ hrel)
  have hu_low_sq : ∀ i : Fin m, (b.repr u ⟨i.val, by omega⟩) ^ 2 = cu ^ 2 := by
    intro i
    have hrel := hu_rel ⟨i.val, by omega⟩
    simp only [i.isLt, ↓reduceIte, sub_eq_zero] at hrel
    exact hrel
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hxu ↦ ?_, fun hx_span ↦ ?_⟩
  · have hmul_expand : x * u = ∑ i : Fin m,
        (b.repr x ⟨i.val, by omega⟩ * b.repr u ⟨i.val, by omega⟩ -
          b.repr x ⟨n - 1, by omega⟩ * cu) • sqOther ⟨i.val, by omega⟩ := by
      rw [hb.mul_eq_sum_repr]
      have hsupp : (∑ k ∈ (b.repr x).support, (b.repr x k * b.repr u k) • (b k * b k)) =
          ∑ k : Fin n, (b.repr x k * b.repr u k) • (b k * b k) :=
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hni ↦ by
          simp [Finsupp.notMem_support_iff.mp hni]
      rw [hsupp, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
        hsq_last, smul_neg, Finset.smul_sum,
        finset_univ_erase_last hn, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simpa using this)),
        ← Finset.sum_subset
          (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
          (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simpa using this)), add_comm, ← sub_eq_add_neg,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_smul]
      · intro j _ hnj
        have hnot : ¬ (j.val < m) := fun hlt ↦
          hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have h0 := hu_mid_zero ⟨j.val - m, by omega⟩
        have hj_eq : (⟨m + (j.val - m), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hj_eq] at h0; simp [h0]
    rw [hmul_expand] at hxu
    have hcoeff_zero : ∀ i : Fin m,
        b.repr x ⟨i.val, by omega⟩ * b.repr u ⟨i.val, by omega⟩ -
          b.repr x ⟨n - 1, by omega⟩ * cu = 0 := by
      intro i
      have heq : ∑ j : Fin (n - 1),
          (if hj : j.val < m then
            b.repr x ⟨j.val, by omega⟩ * b.repr u ⟨j.val, by omega⟩ -
              b.repr x ⟨n - 1, by omega⟩ * cu
          else 0) • sqOther j =
          ∑ l : Fin m,
            (b.repr x ⟨l.val, by omega⟩ * b.repr u ⟨l.val, by omega⟩ -
              b.repr x ⟨n - 1, by omega⟩ * cu) • sqOther ⟨l.val, by omega⟩ := by
        rw [← Finset.sum_subset
          (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
            have := congrArg Fin.val h; simpa using this))]
          refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [l.isLt]
        · intro j _ hnj
          have hnot : ¬ (j.val < m) := fun hlt ↦
            hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hnot]
      have h0 : ∑ j : Fin (n - 1),
          (if hj : j.val < m then
            b.repr x ⟨j.val, by omega⟩ * b.repr u ⟨j.val, by omega⟩ -
              b.repr x ⟨n - 1, by omega⟩ * cu
          else 0) • sqOther j = 0 := heq.trans hxu
      have hi_eq := Fintype.linearIndependent_iff.mp hsq_li _ h0 ⟨i.val, by omega⟩
      simpa [i.isLt] using hi_eq
    let α := b.repr x ⟨n - 1, by omega⟩ * cu⁻¹
    have hdiff_eq : x - α • u = ∑ j : Fin (n - 1 - m),
        b.repr x ⟨m + j.val, by omega⟩ • b ⟨m + j.val, by omega⟩ := by
      apply b.repr.injective; ext k
      rw [map_sub, map_smul, map_sum, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hlast : k.val = n - 1
      · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hlast]
        have hsum0 : (∑ j : Fin (n - 1 - m),
            b.repr (b.repr x ⟨m + j.val, by omega⟩ • b ⟨m + j.val, by omega⟩))
              ⟨n - 1, by omega⟩ = 0 := by
          rw [finsupp_finset_sum_apply_crit]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (⟨m + j.val, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hne]
        rw [hsum0]; dsimp [α]
        change b.repr x ⟨n - 1, by omega⟩ - b.repr x ⟨n - 1, by omega⟩ * cu⁻¹ * cu = 0
        rw [mul_assoc, inv_mul_cancel₀ hcu_ne, mul_one, sub_self]
      · by_cases hlt_m : k.val < m
        · rw [show k = ⟨k.val, by omega⟩ from Fin.ext rfl]
          have hsum0 : (∑ j : Fin (n - 1 - m),
              b.repr (b.repr x ⟨m + j.val, by omega⟩ • b ⟨m + j.val, by omega⟩))
                ⟨k.val, by omega⟩ = 0 := by
            rw [finsupp_finset_sum_apply_crit]; refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : (⟨m + j.val, by omega⟩ : Fin n) ≠ ⟨k.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hne]
          rw [hsum0]
          have hrel := hcoeff_zero ⟨k.val, hlt_m⟩
          have hsq := hu_low_sq ⟨k.val, hlt_m⟩
          have hu_ne : b.repr u ⟨k.val, by omega⟩ ≠ 0 := fun h0 ↦ by
            rw [h0, zero_pow (by omega)] at hsq; exact pow_ne_zero 2 hcu_ne hsq.symm
          dsimp [α]
          have h1 : b.repr x ⟨k.val, by omega⟩ * b.repr u ⟨k.val, by omega⟩ =
              b.repr x ⟨n - 1, by omega⟩ * cu := sub_eq_zero.mp hrel
          have h2 : (b.repr x ⟨k.val, by omega⟩ -
              b.repr x ⟨n - 1, by omega⟩ * cu⁻¹ * b.repr u ⟨k.val, by omega⟩) *
              b.repr u ⟨k.val, by omega⟩ = 0 := by
            calc (b.repr x ⟨k.val, by omega⟩ -
                    b.repr x ⟨n - 1, by omega⟩ * cu⁻¹ * b.repr u ⟨k.val, by omega⟩) *
                    b.repr u ⟨k.val, by omega⟩
                = b.repr x ⟨k.val, by omega⟩ * b.repr u ⟨k.val, by omega⟩ -
                    b.repr x ⟨n - 1, by omega⟩ * cu⁻¹ *
                      (b.repr u ⟨k.val, by omega⟩) ^ 2 := by ring
              _ = b.repr x ⟨n - 1, by omega⟩ * cu -
                    b.repr x ⟨n - 1, by omega⟩ * cu⁻¹ * cu ^ 2 := by rw [h1, hsq]
              _ = 0 := by field_simp [hcu_ne]; ring
          exact (mul_eq_zero.mp h2).resolve_right hu_ne
        · let j₀ : Fin (n - 1 - m) := ⟨k.val - m, by omega⟩
          have hk_eq : k = ⟨m + j₀.val, by omega⟩ := Fin.ext (by simp [j₀]; omega)
          rw [hk_eq, hu_mid_zero j₀, mul_zero, sub_zero]
          rw [finsupp_finset_sum_apply_crit, Finset.sum_eq_single j₀]
          · simp [map_smul, b.repr_self]
          · intro j _ hne
            have hidx_ne : (⟨m + j.val, by omega⟩ : Fin n) ≠ ⟨m + j₀.val, by omega⟩ := by
              intro h; apply hne; ext; have := congrArg Fin.val h; simp at this; omega
            simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hidx_ne]
          · intro hni; exact (hni (Finset.mem_univ j₀)).elim
    have hx_eq : x = α • u + ∑ j : Fin (n - 1 - m),
        b.repr x ⟨m + j.val, by omega⟩ • b ⟨m + j.val, by omega⟩ := by
      rw [← hdiff_eq]; abel
    rw [hx_eq]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, Set.mem_univ _, rfl⟩)))
  · refine Submodule.span_induction (p := fun y _ ↦ y * u = 0)
      (?_) (zero_mul u) (fun a b' _ _ ha hb' ↦ by rw [add_mul, ha, hb', add_zero])
      (fun c a _ ha ↦ by rw [smul_mul_assoc, ha, smul_zero]) hx_span
    rintro _ (rfl | ⟨j, _, rfl⟩)
    · exact husq
    · rw [hb.comm, hb.mul_basis_eq_smul_mul_self u ⟨m + j.val, by omega⟩,
        hu_mid_zero j, zero_smul]

end Lemma65

/-! ### 3. Basis-preserving sign normalization -/

section BasisNormalization

theorem isBasicIdeal_top {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (b : Module.Basis ι K A) :
    IsBasicIdeal b (⊤ : Submodule K A) := by
  rw [isBasicIdeal_iff]
  exact ⟨⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩, Set.univ, by simp [b.span_eq]⟩

theorem isBasicIdeal_bot {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (b : Module.Basis ι K A) :
    IsBasicIdeal b (⊥ : Submodule K A) := by
  rw [isBasicIdeal_iff]
  exact ⟨isTwoSidedIdealSubmodule_bot K, ∅, by simp⟩

theorem isBasicIdeal_reindex_unitsSMul_iff {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n : ℕ}
    (b₀ : Module.Basis ι K A) (e : Fin n ≃ ι) (u : Fin n → Kˣ) (I : Submodule K A) :
    IsBasicIdeal ((b₀.reindex e.symm).unitsSMul u) I ↔ IsBasicIdeal b₀ I := by
  let f : Module.Basis (Fin n) K A := (b₀.reindex e.symm).unitsSMul u
  have hf_eq : ∀ j : Fin n, f j = (u j : K) • b₀ (e j) := fun j ↦ by
    simp [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Units.smul_def]
  have hb_eq : ∀ i : ι, b₀ i = ((u (e.symm i) : K)⁻¹) • f (e.symm i) := fun i ↦ by
    rw [hf_eq (e.symm i), e.apply_symm_apply, smul_smul, inv_mul_cancel₀ (Units.ne_zero _),
      one_smul]
  simp only [isBasicIdeal_iff]
  refine ⟨fun ⟨hI, T, hT⟩ ↦ ⟨hI, e '' T, hT.trans (le_antisymm ?_ ?_)⟩,
      fun ⟨hI, S, hS⟩ ↦ ⟨hI, e.symm '' S, hS.trans (le_antisymm ?_ ?_)⟩⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hjT, rfl⟩
    rw [hf_eq j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e j, ⟨j, hjT, rfl⟩, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨j, hjT, rfl⟩, rfl⟩
    have hbj : b₀ (e j) = ((u j : K)⁻¹) • f j := by
      rw [hf_eq j, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [hbj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjT, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hiS, rfl⟩
    rw [hb_eq i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm i, ⟨i, hiS, rfl⟩, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, hiS, rfl⟩, rfl⟩
    have hfi : f (e.symm i) = (u (e.symm i) : K) • b₀ i := by
      rw [hf_eq (e.symm i), e.apply_symm_apply]
    rw [hfi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiS, rfl⟩)

private theorem exists_generator_mul_self_eq_zero_of_finrank_eq_one_crit {K A : Type*}
    [Field K] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hsolv : IsSolvable K A) {U : NonUnitalSubalgebra K A}
    (hU : Module.finrank K ↥U = 1) :
    ∃ v : A, v ≠ 0 ∧ v * v = 0 ∧ U.toSubmodule = Submodule.span K {v} := by
  obtain ⟨u, hu0⟩ : ∃ u : U, u ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton U := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := U); omega
  have hu_ne : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have : FiniteDimensional K ↥U :=
    FiniteDimensional.of_injective U.toSubmodule.subtype Subtype.val_injective
  have hsp_top : Submodule.span K ({u} : Set U) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, hU])
  have hspan_eq : Submodule.span K {u.1} = U.toSubmodule := by
    apply le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.2))
    intro x hx
    have hx' : (⟨x, hx⟩ : U) ∈ Submodule.span K ({u} : Set U) := hsp_top ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hx' with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  have hmul_in : u.1 * u.1 ∈ U.toSubmodule := U.mul_mem u.2 u.2
  rcases Submodule.mem_span_singleton.mp (hspan_eq ▸ hmul_in) with ⟨c, hc⟩
  have hc0 : c = 0 := by
    by_contra hc_ne
    refine not_isSolvable_of_isNonzeroIdempotent (R := K) (u := c⁻¹ • u.1)
      ⟨smul_ne_zero (inv_ne_zero hc_ne) hu_ne, ?_⟩ hsolv
    rw [smul_mul_assoc, mul_smul_comm, ← hc, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  exact ⟨u.1, hu_ne, by rw [← hc, hc0, zero_smul], hspan_eq.symm⟩

private theorem exists_avoid_index_representation_crit {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Fintype ι] [DecidableEq ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcodim : Module.finrank K (squareSubmodule K A) + 1 = Fintype.card ι) :
    ∃ (i₀ : ι) (c : {i : ι // i ≠ i₀} → K),
      LinearIndependent K (fun j : {i : ι // i ≠ i₀} ↦ b j.1 * b j.1) ∧
      b i₀ * b i₀ = ∑ j : {i : ι // i ≠ i₀}, c j • (b j.1 * b j.1) ∧
      ∀ x : A, x * x = 0 → ∀ j : {i : ι // i ≠ i₀},
        (b.repr x j.1) ^ 2 + (b.repr x i₀) ^ 2 * c j = 0 := by
  have hsq_span : squareSubmodule K A = Submodule.span K (Set.range fun i ↦ b i * b i) :=
    squareSubmodule_eq_span_mul_self b hb
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range fun i : ι ↦ b i * b i)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  have := hs_fin.fintype
  have hs_card : Fintype.card s = Fintype.card ι - 1 := by
    have h1 : Module.finrank K (squareSubmodule K A) = Fintype.card s := by
      rw [hsq_span, ← hs_span]
      conv_lhs => rw [← Subtype.range_coe (s := s)]
      exact finrank_span_eq_card hs_li
    omega
  let f_idx : s → ι := fun x ↦ Classical.choose (hs_sub x.2)
  have hf_idx : ∀ x : s, b (f_idx x) * b (f_idx x) = x.1 := fun x ↦
    Classical.choose_spec (hs_sub x.2)
  have hf_inj : Function.Injective f_idx := fun x y hxy ↦
    Subtype.ext ((hf_idx x).symm.trans ((congrArg (fun i ↦ b i * b i) hxy).trans (hf_idx y)))
  have hnot_surj : ¬ Function.Surjective f_idx := fun hsurj ↦ by
    have := Fintype.card_le_of_surjective f_idx hsurj; omega
  obtain ⟨i₀, hi₀_not⟩ : ∃ i₀ : ι, ∀ x : s, f_idx x ≠ i₀ := by
    by_contra hall; push Not at hall; exact hnot_surj hall
  have hrest_card : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have hbij : Function.Bijective
      (fun x : s ↦ (⟨f_idx x, hi₀_not x⟩ : {i : ι // i ≠ i₀})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hxy ↦ hf_inj (congrArg Subtype.val hxy), by omega⟩
  let g_other : {i : ι // i ≠ i₀} → s := fun j ↦ (hbij.2 j).choose
  have hg_other : ∀ j : {i : ι // i ≠ i₀}, f_idx (g_other j) = j.1 := fun j ↦
    congrArg Subtype.val (hbij.2 j).choose_spec
  have hli_other : LinearIndependent K (fun j : {i : ι // i ≠ i₀} ↦ b j.1 * b j.1) := by
    have hcomp : (fun j : {i : ι // i ≠ i₀} ↦ b j.1 * b j.1) =
        (fun x : s ↦ x.1) ∘ g_other := funext fun j ↦ by
      simp only [Function.comp_apply, ← hg_other j, hf_idx]
    rw [hcomp]
    exact hs_li.comp g_other fun j₁ j₂ heq ↦
      Subtype.ext (by rw [← hg_other j₁, ← hg_other j₂, heq])
  let Rest := {i : ι // i ≠ i₀}
  have hRest_card : Fintype.card Rest = Fintype.card ι - 1 := hrest_card
  let sq_vec : Rest → squareSubmodule K A := fun j ↦
    ⟨b j.1 * b j.1, mul_mem_squareSubmodule (b j.1) (b j.1)⟩
  have hsq_li : LinearIndependent K sq_vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    refine Fintype.linearIndependent_iff.mp hli_other c ?_
    simpa [sq_vec] using congrArg Subtype.val hc
  have hsq_top : ⊤ ≤ Submodule.span K (Set.range sq_vec) :=
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hsq_li]; omega)).ge
  let b_sq : Module.Basis Rest K (squareSubmodule K A) := Module.Basis.mk hsq_li hsq_top
  let c : Rest → K := fun j ↦
    b_sq.repr ⟨b i₀ * b i₀, mul_mem_squareSubmodule (b i₀) (b i₀)⟩ j
  have hi₀_sq : b i₀ * b i₀ = ∑ j : Rest, c j • (b j.1 * b j.1) := by
    have h1 := (b_sq.sum_repr ⟨b i₀ * b i₀, mul_mem_squareSubmodule (b i₀) (b i₀)⟩).symm
    simpa [b_sq, sq_vec, c] using congrArg Subtype.val h1
  refine ⟨i₀, c, hli_other, hi₀_sq, fun x hx j ↦ ?_⟩
  have h0 : ∑ l : Rest, ((b.repr x l.1) ^ 2 + (b.repr x i₀) ^ 2 * c l) • (b l.1 * b l.1) = 0 := by
    rw [← hx, hb.mul_eq_sum_repr, Finset.sum_subset (Finset.subset_univ (b.repr x).support),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i ↦ i ≠ i₀)
        (fun i ↦ by simp [Finset.mem_erase])
        (fun i ↦ (b.repr x i * b.repr x i) • (b i * b i)),
      hi₀_sq, Finset.smul_sum, add_comm, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [smul_smul, ← add_smul]; ring_nf
    · intro _ _ hnx; simp [Finsupp.notMem_support_iff.mp hnx]
  exact Fintype.linearIndependent_iff.mp hli_other _ h0 j

/-- Signed basis combination `∑ i < m, (±1) • f i + f (n - 1)` for normalized absolute nilpotent
elements. -/
@[expose] noncomputable def normalizedSignedVec {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {n m : ℕ} (hn : 1 ≤ n) (_hm : m ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (ε : Fin m → Bool) : A :=
  (∑ i : Fin m, (if ε i then (1 : K) else -1) • f ⟨i.val, by omega⟩) +
    f ⟨n - 1, by omega⟩

theorem normalizedSignedVec_def {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (ε : Fin m → Bool) :
    normalizedSignedVec hn hm f ε =
      (∑ i : Fin m, (if ε i then (1 : K) else -1) • f ⟨i.val, by omega⟩) +
        f ⟨n - 1, by omega⟩ := rfl

/-- Coordinates of `normalizedSignedVec hn hm f ε` in the basis `f`. -/
theorem repr_normalizedSignedVec {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (ε : Fin m → Bool) (k : Fin n) :
    f.repr (normalizedSignedVec hn hm f ε) k =
      if k.val = n - 1 then 1
      else if hk : k.val < m then (if ε ⟨k.val, hk⟩ then (1 : K) else -1)
      else 0 := by
  classical
  dsimp only [normalizedSignedVec]
  rw [map_add, map_sum, f.repr_self, Finsupp.add_apply, finsupp_finset_sum_apply_crit]
  by_cases hlast : k.val = n - 1
  · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hlast
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h), hkeq, Finsupp.single_eq_same,
      Finset.sum_eq_zero, zero_add]
    intro i _
    rw [map_smul, f.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by
      intro h; have := congrArg Fin.val h; simp at this; omega), smul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast),
      Finsupp.single_eq_of_ne (fun h ↦ hlast (congrArg Fin.val h)), add_zero]
    by_cases hlt : k.val < m
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.val, hlt⟩]
      · rw [map_smul, f.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro i _ hi
        rw [map_smul, f.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by
          intro h; exact hi (Fin.ext (congrArg Fin.val h).symm)), smul_zero]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro i _
      rw [map_smul, f.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by
        intro h; apply hlt; have hv := congrArg Fin.val h; dsimp only at hv; omega), smul_zero]

/-- Reindexing and rescaling an arbitrary natural basis `b₀` of a solvable evolution algebra with
maximum index of solvability (over a field of characteristic `≠ 2`) into canonical normalized form
`f ⟨n - 1⟩² = -∑ i < m, f i²` without changing which submodules are basic ideals. -/
theorem exists_normalized_basis_from_basis {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) (hn : 1 ≤ Module.finrank K A)
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A) :
    ∃ (m : ℕ) (hm : m ≤ Module.finrank K A - 1)
      (e : Fin (Module.finrank K A) ≃ ι) (u : Fin (Module.finrank K A) → Kˣ),
      let f : Module.Basis (Fin (Module.finrank K A)) K A := (b₀.reindex e.symm).unitsSMul u
      IsNaturalBasis f ∧
      f ⟨Module.finrank K A - 1, by omega⟩ * f ⟨Module.finrank K A - 1, by omega⟩ =
        - ∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩) ∧
      LinearIndependent K
        (fun j : Fin (Module.finrank K A - 1) ↦
          f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩) ∧
      (∀ ε : Fin m → Bool,
        let v := normalizedSignedVec hn hm f ε
        v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1) ∧
      (∀ U : NonUnitalSubalgebra K A, Module.finrank K ↥U = 1 →
        ∃! ε : Fin m → Bool, U.toSubmodule = Submodule.span K {normalizedSignedVec hn hm f ε}) := by
  have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
  have := Fintype.ofFinite ι
  classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let n := Module.finrank K A
  have hn' : 1 ≤ n := hn
  have hcard : Fintype.card ι = n := (Module.finrank_eq_card_basis b₀).symm
  have hcodim : Module.finrank K (squareSubmodule K A) + 1 = n :=
    (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
      (IsEvolutionAlgebra.of_basis b₀ hb₀) hsolv hn).mp hmax
  obtain ⟨i_last, c_coeff, hli_other, hlast_sq, hrel_sq⟩ :=
    exists_avoid_index_representation_crit b₀ hb₀ (hcard ▸ hcodim)
  let Rest := {i : ι // i ≠ i_last}
  have hrest_card : Fintype.card Rest = n - 1 := by
    rw [Fintype.card_subtype_compl]; simp [hcard]
  have hdim_pen : Module.finrank K (derivedSeries K A (n - 1)) = 1 := by
    have h := hmax.finrank_derivedSeries (k := n - 1) (by omega); omega
  obtain ⟨⟨u₀, hu₀_mem⟩, hu₀_ne0⟩ : ∃ u : derivedSeries K A (n - 1), u ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton (derivedSeries K A (n - 1)) := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := derivedSeries K A (n - 1)); omega
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu₀_ne0 (Subtype.ext h)
  have hu₀_sq : u₀ * u₀ = 0 := by
    have hmem : u₀ * u₀ ∈ derivedSeries K A n := by
      rw [show n = (n - 1) + 1 by omega, derivedSeries_succ]
      exact mul_mem_mulSubmodule hu₀_mem hu₀_mem
    have hbot : derivedSeries K A n = ⊥ := by have h := hmax.2.1; rwa [Nat.add_sub_cancel] at h
    rwa [hbot, Submodule.mem_bot] at hmem
  have hrel₀ := hrel_sq u₀ hu₀_sq
  have hu₀_last_ne : b₀.repr u₀ i_last ≠ 0 := by
    intro hlast0; refine hu₀_ne (b₀.repr.injective ?_); ext i; rw [map_zero, Finsupp.zero_apply]
    by_cases hi : i = i_last
    · exact hi ▸ hlast0
    · have hsq0 := hrel₀ ⟨i, hi⟩
      rw [hlast0, zero_pow (by omega), zero_mul, add_zero] at hsq0
      exact mul_self_eq_zero.mp (sq (b₀.repr u₀ i) ▸ hsq0)
  let α₀ : Rest → K := fun j ↦ b₀.repr u₀ j.1 / b₀.repr u₀ i_last
  have hc_eq_neg_sq : ∀ j : Rest, c_coeff j = - (α₀ j) ^ 2 := fun j ↦ by
    have h1 := hrel₀ j; dsimp only [α₀]; field_simp [hu₀_last_ne] at h1 ⊢; linear_combination h1
  let S_nz : Finset Rest := Finset.univ.filter (fun j ↦ c_coeff j ≠ 0)
  let S_z : Finset Rest := Finset.univ.filter (fun j ↦ c_coeff j = 0)
  let m := S_nz.card
  have hm_le : m ≤ n - 1 := by
    have := Finset.card_filter_le (Finset.univ : Finset Rest) (fun j ↦ c_coeff j ≠ 0)
    rw [Finset.card_univ, hrest_card] at this; exact this
  have hSz_card : S_z.card = n - 1 - m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Rest))
      (fun j ↦ c_coeff j ≠ 0)
    simp only [ne_eq, Decidable.not_not, Finset.card_univ, hrest_card] at hsum
    change m + S_z.card = n - 1 at hsum; omega
  let e_nz : Fin m ≃ S_nz := S_nz.equivFin.symm
  let e_z : Fin (n - 1 - m) ≃ S_z := (finCongr hSz_card.symm).trans S_z.equivFin.symm
  let fwd : Fin n → ι := fun k ↦
    if h1 : k.val < m then (e_nz ⟨k.val, h1⟩).1.1
    else if h2 : k.val < n - 1 then (e_z ⟨k.val - m, by omega⟩).1.1 else i_last
  have hfwd_inj : Function.Injective fwd := by
    intro k₁ k₂ heq; dsimp only [fwd] at heq
    by_cases h1 : k₁.val < m
    · by_cases h2 : k₂.val < m
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (by
          simpa using congrArg Fin.val (e_nz.injective (Subtype.ext (Subtype.ext heq))))
      · by_cases h3 : k₂.val < n - 1
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exfalso
          have hm1 := (e_nz ⟨k₁.val, h1⟩).2
          have hm2 := (e_z ⟨k₂.val - m, by omega⟩).2
          rw [← (Subtype.ext heq :
            (e_nz ⟨k₁.val, h1⟩).1 = (e_z ⟨k₂.val - m, by omega⟩).1)] at hm2
          simp only [S_nz, S_z, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
          exact hm1 hm2
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exact absurd heq (e_nz ⟨k₁.val, h1⟩).1.2
    · by_cases h2 : k₁.val < n - 1
      · by_cases h3 : k₂.val < m
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exfalso
          have hm1 := (e_z ⟨k₁.val - m, by omega⟩).2
          have hm2 := (e_nz ⟨k₂.val, h3⟩).2
          rw [← (Subtype.ext heq :
            (e_z ⟨k₁.val - m, by omega⟩).1 = (e_nz ⟨k₂.val, h3⟩).1)] at hm2
          simp only [S_nz, S_z, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
          exact hm2 hm1
        · by_cases h4 : k₂.val < n - 1
          · simp only [h1, h2, h3, h4, ↓reduceDIte] at heq
            have hv := congrArg Fin.val (e_z.injective (Subtype.ext (Subtype.ext heq)))
            simp only at hv; exact Fin.ext (by omega)
          · simp only [h1, h2, h3, h4, ↓reduceDIte] at heq
            exact absurd heq (e_z ⟨k₁.val - m, by omega⟩).1.2
      · by_cases h3 : k₂.val < m
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exact absurd heq.symm (e_nz ⟨k₂.val, h3⟩).1.2
        · by_cases h4 : k₂.val < n - 1
          · simp only [h1, h2, h3, h4, ↓reduceDIte] at heq
            exact absurd heq.symm (e_z ⟨k₂.val - m, by omega⟩).1.2
          · exact Fin.ext (by omega)
  let e : Fin n ≃ ι := Equiv.ofBijective fwd
    ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, by rw [Fintype.card_fin, hcard]⟩)
  let u : Fin n → Kˣ := fun k ↦
    if hk : k.val < m then Units.mk0 (α₀ (e_nz ⟨k.val, hk⟩).1) fun h0 ↦ by
      have hmem := (e_nz ⟨k.val, hk⟩).2
      simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [hc_eq_neg_sq, h0, zero_pow (by omega), neg_zero] at hmem; exact hmem rfl
    else 1
  let f : Module.Basis (Fin n) K A := (b₀.reindex e.symm).unitsSMul u
  have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
    simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      smul_mul_assoc, mul_smul_comm]
    rw [hb₀ (e i) (e j) (fun h ↦ hij (e.injective h)), smul_zero, smul_zero]
  have hf_nz : ∀ i : Fin m,
      f ⟨i.val, by omega⟩ = α₀ (e_nz i).1 • b₀ (e_nz i).1.1 := fun i ↦ by
    simp [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, e, fwd, u, i.isLt]
  have he_last : e ⟨n - 1, by omega⟩ = i_last := by
    have h1 : ¬ (n - 1 < m) := by omega
    simp [e, fwd, h1]
  have hf_last : f ⟨n - 1, by omega⟩ = b₀ i_last := by
    have h1 : ¬ (n - 1 < m) := by omega
    simp [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, he_last, u, h1]
  have hsq_formula :
      f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
        - ∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩) := by
    rw [hf_last, hlast_sq]
    have hpart : ∑ j : Rest, c_coeff j • (b₀ j.1 * b₀ j.1) =
        (∑ j ∈ S_nz, c_coeff j • (b₀ j.1 * b₀ j.1)) +
        (∑ j ∈ S_z, c_coeff j • (b₀ j.1 * b₀ j.1)) := by
      have hunion : S_nz ∪ S_z = Finset.univ := by
        ext j; simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    rw [hpart, Finset.sum_eq_zero (s := S_z) (fun j hj ↦ by
      simp only [S_z, Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [hj, zero_smul]),
      add_zero, ← Finset.sum_coe_sort S_nz (fun j ↦ c_coeff j • (b₀ j.1 * b₀ j.1)),
      ← Equiv.sum_comp e_nz (fun j : S_nz ↦ c_coeff j.1 • (b₀ j.1.1 * b₀ j.1.1)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf_nz i, smul_mul_assoc, mul_smul_comm, smul_smul, hc_eq_neg_sq (e_nz i).1, neg_smul, sq]
  have hli_f_other : LinearIndependent K
      (fun j : Fin (n - 1) ↦ f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum_eq : ∑ j : Fin (n - 1),
        (g j * (u ⟨j.val, by omega⟩ : K) ^ 2) • (b₀ (e ⟨j.val, by omega⟩) *
          b₀ (e ⟨j.val, by omega⟩)) = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfj : f ⟨j.val, by omega⟩ = (u ⟨j.val, by omega⟩ : K) • b₀ (e ⟨j.val, by omega⟩) := by
        simp [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Units.smul_def]
      rw [hfj, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, sq, mul_assoc]
    have hcomp : LinearIndependent K
        (fun j : Fin (n - 1) ↦ b₀ (e ⟨j.val, by omega⟩) * b₀ (e ⟨j.val, by omega⟩)) := by
      have heq : (fun j : Fin (n - 1) ↦ b₀ (e ⟨j.val, by omega⟩) * b₀ (e ⟨j.val, by omega⟩)) =
          (fun r : Rest ↦ b₀ r.1 * b₀ r.1) ∘ fun j : Fin (n - 1) ↦ ⟨e ⟨j.val, by omega⟩, by
            intro h
            have hval := congrArg Fin.val (e.injective (h.trans he_last.symm))
            simp only at hval; omega⟩ := by
        ext j; rfl
      rw [heq]
      exact hli_other.comp _ fun j₁ j₂ h ↦
        Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg Subtype.val h)))
    have hg0 := Fintype.linearIndependent_iff.mp hcomp _ hsum_eq
    intro j; exact (mul_eq_zero.mp (hg0 j)).resolve_right (pow_ne_zero 2 (Units.ne_zero _))
  have hgen_nz : ∀ ε : Fin m → Bool, normalizedSignedVec hn' hm_le f ε ≠ 0 := fun ε h0 ↦ by
    have h1 := repr_normalizedSignedVec hn' hm_le f ε ⟨n - 1, by omega⟩
    rw [h0, map_zero, Finsupp.zero_apply] at h1; simp at h1
  have hgen_sq : ∀ ε : Fin m → Bool,
      normalizedSignedVec hn' hm_le f ε * normalizedSignedVec hn' hm_le f ε = 0 := by
    intro ε; rw [hf_nat.mul_eq_sum_repr]
    have hsupp_eq :
        (∑ i ∈ (f.repr (normalizedSignedVec hn' hm_le f ε)).support,
          ((f.repr (normalizedSignedVec hn' hm_le f ε)) i *
            (f.repr (normalizedSignedVec hn' hm_le f ε)) i) • (f i * f i)) =
        ∑ i : Fin n,
          ((f.repr (normalizedSignedVec hn' hm_le f ε)) i *
            (f.repr (normalizedSignedVec hn' hm_le f ε)) i) • (f i * f i) :=
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hnx ↦ by
        simp [Finsupp.notMem_support_iff.mp hnx]
    rw [hsupp_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
      repr_normalizedSignedVec hn' hm_le f ε ⟨n - 1, by omega⟩,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, one_smul,
      hsq_formula, add_comm, add_eq_zero_iff_eq_neg, neg_neg,
      finset_univ_erase_last hn', Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this)),
      ← Finset.sum_subset
        (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
        (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_ne_last : (⟨i.val, by omega⟩ : Fin n).val ≠ n - 1 := by dsimp only; omega
      rw [repr_normalizedSignedVec hn' hm_le f ε ⟨i.val, by omega⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne_last)]
      simp only [i.isLt, ↓reduceDIte]
      cases ε i <;> simp
    · intro j _ hnj
      have hnot : ¬ (j.val < m) := fun hlt ↦
        hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hj_ne_last : (⟨j.val, by omega⟩ : Fin n).val ≠ n - 1 := by dsimp only; omega
      rw [repr_normalizedSignedVec hn' hm_le f ε ⟨j.val, by omega⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne_last)]
      simp only [hnot, ↓reduceDIte, zero_mul, zero_smul]
  refine ⟨m, hm_le, e, u, hf_nat, hsq_formula, hli_f_other,
    fun ε ↦ ⟨hgen_sq ε, finrank_span_singleton (hgen_nz ε)⟩, fun U hU ↦ ?_⟩
  obtain ⟨w, hw_ne, hw_sq, hw_span⟩ :=
    exists_generator_mul_self_eq_zero_of_finrank_eq_one_crit hsolv hU
  have hrel_w : ∀ j : Fin (n - 1),
      (f.repr w ⟨j.val, by omega⟩) ^ 2 -
        (if j.val < m then (f.repr w ⟨n - 1, by omega⟩) ^ 2 else 0) = 0 := by
    have h0 : ∑ j : Fin (n - 1),
        ((f.repr w ⟨j.val, by omega⟩) ^ 2 -
          (if j.val < m then (f.repr w ⟨n - 1, by omega⟩) ^ 2 else 0)) •
          (f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩) = 0 := by
      rw [← hw_sq, hf_nat.mul_eq_sum_repr]
      have hsupp : (∑ i ∈ (f.repr w).support, (f.repr w i * f.repr w i) • (f i * f i)) =
          ∑ i : Fin n, (f.repr w i * f.repr w i) • (f i * f i) :=
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hni ↦ by
          simp [Finsupp.notMem_support_iff.mp hni]
      rw [hsupp, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
        hsq_formula, smul_neg, Finset.smul_sum,
        finset_univ_erase_last hn', Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simpa using this))]
      have hm_sum : ∑ i : Fin m,
          ((f.repr w ⟨n - 1, by omega⟩ * f.repr w ⟨n - 1, by omega⟩) •
            (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩)) =
          ∑ j : Fin (n - 1),
            (if j.val < m then (f.repr w ⟨n - 1, by omega⟩) ^ 2 else 0) •
              (f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩) := by
        rw [← Finset.sum_subset
          (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
            have := congrArg Fin.val h; simpa using this))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [i.isLt, sq]
        · intro j _ hnj
          have hnot : ¬ (j.val < m) := fun hlt ↦
            hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hnot]
      rw [hm_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [sub_smul, sq]
    exact Fintype.linearIndependent_iff.mp hli_f_other _ h0
  have hw_last_ne : f.repr w ⟨n - 1, by omega⟩ ≠ 0 := by
    intro h0; refine hw_ne (f.repr.injective ?_); ext k; rw [map_zero, Finsupp.zero_apply]
    by_cases hk : k.val = n - 1
    · exact (Fin.ext hk : k = ⟨n - 1, by omega⟩) ▸ h0
    · have hrel := hrel_w ⟨k.val, by omega⟩
      have hsq0 : (f.repr w ⟨k.val, by omega⟩) ^ 2 = 0 := by simpa [h0] using hrel
      exact mul_self_eq_zero.mp (sq (f.repr w ⟨k.val, by omega⟩) ▸ hsq0)
  let w' := (f.repr w ⟨n - 1, by omega⟩)⁻¹ • w
  have hw'_span : Submodule.span K {w'} = Submodule.span K {w} :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hw_last_ne)) w
  have hw'_last : f.repr w' ⟨n - 1, by omega⟩ = 1 := by simp [w', inv_mul_cancel₀ hw_last_ne]
  let ε : Fin m → Bool := fun i ↦ decide (f.repr w' ⟨i.val, by omega⟩ = 1)
  have hw'_eq : w' = normalizedSignedVec hn' hm_le f ε := by
    apply f.repr.injective; ext k
    rw [repr_normalizedSignedVec hn' hm_le f ε k]
    by_cases hk_last : k.val = n - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_last h)]
      exact (Fin.ext hk_last : k = ⟨n - 1, by omega⟩) ▸ hw'_last
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_last)]
      have hk_lt : k.val < n - 1 := by omega
      by_cases hk_m : k.val < m
      · simp only [hk_m, ↓reduceDIte]
        have hrel_i := hrel_w ⟨k.val, hk_lt⟩; simp only [hk_m, ↓reduceIte, sub_eq_zero] at hrel_i
        have hsq_w : (f.repr w' ⟨k.val, by omega⟩) ^ 2 = (1 : K) ^ 2 := by
          simp only [w', map_smul, Finsupp.smul_apply, smul_eq_mul, mul_pow, hrel_i]
          field_simp [hw_last_ne]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_w with hpos | hneg
        · simp [ε, hpos]
        · have hne1 : (-1 : K) ≠ 1 := fun h1 ↦ h2ne (by linear_combination -h1)
          simp [ε, hneg, hne1]
      · simp only [hk_m, ↓reduceDIte]
        have hrel_k := hrel_w ⟨k.val, hk_lt⟩; simp only [hk_m, ↓reduceIte, sub_zero] at hrel_k
        have hk_eq : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.ext rfl
        simp only [w', map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero]
        right; rw [← hk_eq]; exact mul_self_eq_zero.mp (sq (f.repr w ⟨k.val, k.isLt⟩) ▸ hrel_k)
  refine ⟨ε, hw_span.trans (hw'_span.symm.trans
    (congrArg (fun x ↦ Submodule.span K {x}) hw'_eq)), fun ε' hε' ↦ ?_⟩
  have hsp : Submodule.span K {normalizedSignedVec hn' hm_le f ε'} =
      Submodule.span K {normalizedSignedVec hn' hm_le f ε} :=
    hε'.symm.trans (hw_span.trans (hw'_span.symm.trans
      (congrArg (fun x ↦ Submodule.span K {x}) hw'_eq)))
  rcases Submodule.mem_span_singleton.mp
    (hsp ▸ Submodule.mem_span_singleton_self _) with ⟨r, hr⟩
  have hr1 : r = 1 := by
    have hcoord := congrArg (fun x ↦ f.repr x ⟨n - 1, by omega⟩) hr
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, repr_normalizedSignedVec,
      repr_normalizedSignedVec] at hcoord
    simpa using hcoord
  rw [hr1, one_smul] at hr; ext i
  have hcoordi := congrArg (fun x ↦ f.repr x ⟨i.val, by omega⟩) hr
  have hi_ne_last : i.val ≠ n - 1 := by have := i.isLt; omega
  simp only [repr_normalizedSignedVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne_last),
    i.isLt, ↓reduceDIte] at hcoordi
  cases hε'i : ε' i <;> cases hεi : ε i <;>
    simp only [hε'i, hεi, Bool.false_eq_true, ↓reduceIte] at hcoordi ⊢
  · exfalso; apply h2ne; linear_combination hcoordi
  · exfalso; apply h2ne; linear_combination -hcoordi

end BasisNormalization

end Papers.arxiv_2502_05619
end
