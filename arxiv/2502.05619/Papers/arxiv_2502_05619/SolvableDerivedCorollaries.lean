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

public import Papers.arxiv_2502_05619.SolvableDerivedNecessary

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Necessary Condition for Modularity Along the Derived Series (`Corollary 6.8`)

Formalization of Remark 6.7 (`main.tex:816`), Corollary 6.8, and
Remark 6.9 (`main.tex:826`, including disproof of the literal `e₄² = -e₂ + e₃ + e₄` sign typo
and verification of the sharp `e₄² = -e₂ - e₃ - e₄` counterexample) of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Remark 6.7 (`e₃² = -e₁²` without basic derived ideals) -/

section Remark67
variable (K : Type*) [Field K]

/-- Structure matrix for **Remark 6.7** (`arXiv:2502.05619`, `main.tex:816`):
`e₁² = e₂`, `e₂² = e₁ + e₃`, `e₃² = -e₂`. -/
def remark67Matrix (K : Type*) [Zero K] [One K] [Neg K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => 1 | 1, 2 => 1
    | 2, 1 => -1
    | _, _ => 0

private theorem remark67_e0_sq :
    stdBasis (remark67Matrix K) 0 * stdBasis (remark67Matrix K) 0 =
      stdBasis (remark67Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [stdBasis_apply]; fin_cases j <;> simp [remark67Matrix]

private theorem remark67_e1_sq :
    stdBasis (remark67Matrix K) 1 * stdBasis (remark67Matrix K) 1 =
      stdBasis (remark67Matrix K) 0 + stdBasis (remark67Matrix K) 2 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp [remark67Matrix]

private theorem remark67_e2_sq :
    stdBasis (remark67Matrix K) 2 * stdBasis (remark67Matrix K) 2 =
      -stdBasis (remark67Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp [remark67Matrix]

theorem remark67_e2_sq_eq_neg_e0_sq :
    stdBasis (remark67Matrix K) 2 * stdBasis (remark67Matrix K) 2 =
      -(stdBasis (remark67Matrix K) 0 * stdBasis (remark67Matrix K) 0) := by
  rw [remark67_e0_sq, remark67_e2_sq]

theorem remark67_derivedSeries_one :
    derivedSeries K (OfMatrix (remark67Matrix K)) 1 =
      Submodule.span K {stdBasis (remark67Matrix K) 1,
        stdBasis (remark67Matrix K) 0 + stdBasis (remark67Matrix K) 2} := by
  let b := stdBasis (remark67Matrix K)
  rw [derivedSeries_one, squareSubmodule_eq_span_mul_self b (isNaturalBasis_stdBasis _)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · change b 0 * b 0 ∈ _; rw [remark67_e0_sq]; exact Submodule.subset_span (Set.mem_insert _ _)
    · change b 1 * b 1 ∈ _; rw [remark67_e1_sq]; exact Submodule.subset_span (Or.inr rfl)
    · change b 2 * b 2 ∈ _
      rw [remark67_e2_sq]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  · rintro _ (rfl | rfl)
    · rw [← remark67_e0_sq K]; exact Submodule.subset_span ⟨0, rfl⟩
    · rw [← remark67_e1_sq K]; exact Submodule.subset_span ⟨1, rfl⟩

theorem remark67_derivedSeries_two :
    derivedSeries K (OfMatrix (remark67Matrix K)) 2 =
      Submodule.span K {stdBasis (remark67Matrix K) 0 + stdBasis (remark67Matrix K) 2} := by
  let E := OfMatrix (remark67Matrix K)
  let b := stdBasis (remark67Matrix K)
  have hb := isNaturalBasis_stdBasis (remark67Matrix K)
  have hsum_sq : (b 0 + b 2) * (b 0 + b 2) = 0 := by
    rw [add_mul, mul_add, mul_add, hb 0 2 (by decide), hb 2 0 (by decide),
      remark67_e0_sq, remark67_e2_sq]; abel
  have h1s : b 1 * (b 0 + b 2) = 0 := by
    rw [mul_add, hb 1 0 (by decide), hb 1 2 (by decide), add_zero]
  have hs1 : (b 0 + b 2) * b 1 = 0 := by rw [hb.comm, h1s]
  rw [show derivedSeries K E 2 = derivedSeries K E (1 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 1), remark67_derivedSeries_one]
  refine le_antisymm (mulSubmodule_le_iff.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx y hy
    rcases Submodule.mem_span_pair.mp hx with ⟨a₁, c₁, rfl⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨a₂, c₂, rfl⟩
    have hmul : (a₁ • b 1 + c₁ • (b 0 + b 2)) * (a₂ • b 1 + c₂ • (b 0 + b 2)) =
        (a₁ * a₂) • (b 0 + b 2) := by
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc]
      simp only [mul_smul_comm]
      simp only [smul_smul, h1s, hs1, hsum_sq]
      rw [remark67_e1_sq]
      module
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    rw [← remark67_e1_sq K]
    exact mul_mem_mulSubmodule (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert _ _))

theorem remark67_derivedSeries_three :
    derivedSeries K (OfMatrix (remark67Matrix K)) 3 = ⊥ := by
  let E := OfMatrix (remark67Matrix K)
  let b := stdBasis (remark67Matrix K)
  have hb := isNaturalBasis_stdBasis (remark67Matrix K)
  have hsum_sq : (b 0 + b 2) * (b 0 + b 2) = 0 := by
    rw [add_mul, mul_add, mul_add, hb 0 2 (by decide), hb 2 0 (by decide),
      remark67_e0_sq, remark67_e2_sq]; abel
  rw [show derivedSeries K E 3 = derivedSeries K E (2 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 2), remark67_derivedSeries_two,
    eq_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [smul_mul_assoc, mul_smul_comm, hsum_sq, smul_zero, smul_zero, Submodule.mem_bot]

theorem remark67_hasMaxSolvabilityIndex :
    HasMaxSolvabilityIndex K (OfMatrix (remark67Matrix K)) := by
  have hfin : Module.finrank K (OfMatrix (remark67Matrix K)) = 3 := by
    rw [Module.finrank_eq_card_basis (stdBasis (remark67Matrix K)), Fintype.card_fin]
  rw [hasMaxSolvabilityIndex_iff, hfin]
  refine ⟨by omega, remark67_derivedSeries_three K, fun _ h2 ↦ ?_⟩
  have hmem : stdBasis (remark67Matrix K) 0 + stdBasis (remark67Matrix K) 2 ∈
      derivedSeries K (OfMatrix (remark67Matrix K)) 2 := by
    rw [remark67_derivedSeries_two]; exact Submodule.subset_span rfl
  rw [h2, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  simp [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at h0

theorem remark67_not_isBasicIdeal_derivedSeries_one :
    ¬ IsBasicIdeal (stdBasis (remark67Matrix K))
      (derivedSeries K (OfMatrix (remark67Matrix K)) 1) := by
  rw [isBasicIdeal_iff]; rintro ⟨_, S, hS⟩
  let b := stdBasis (remark67Matrix K)
  have hmem : b 0 + b 2 ∈ Submodule.span K (b '' S) := by
    rw [← hS, remark67_derivedSeries_one]; exact Submodule.subset_span (Or.inr rfl)
  have hsupp := (mem_span_image_iff_support_subset b S (b 0 + b 2)).mp hmem
  have h0S : (0 : Fin 3) ∈ S := hsupp (Finset.mem_coe.mpr (by
    rw [mem_support_iff, map_add, b.repr_self, b.repr_self]; simp))
  have hb0 : b 0 ∈ derivedSeries K (OfMatrix (remark67Matrix K)) 1 :=
    hS ▸ Submodule.subset_span ⟨0, h0S, rfl⟩
  rw [remark67_derivedSeries_one] at hb0
  rcases Submodule.mem_span_pair.mp hb0 with ⟨a, c, hac⟩
  have h0 := congrFun hac 0
  have h2 := congrFun hac 2
  simp only [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, zero_add, add_zero] at h0 h2
  rw [h2] at h0; exact one_ne_zero h0.symm

theorem remark67_not_isBasicIdeal_derivedSeries_two :
    ¬ IsBasicIdeal (stdBasis (remark67Matrix K))
      (derivedSeries K (OfMatrix (remark67Matrix K)) 2) := by
  rw [isBasicIdeal_iff]; rintro ⟨_, S, hS⟩
  let b := stdBasis (remark67Matrix K)
  have hmem : b 0 + b 2 ∈ Submodule.span K (b '' S) := by
    rw [← hS, remark67_derivedSeries_two]; exact Submodule.subset_span rfl
  have hsupp := (mem_span_image_iff_support_subset b S (b 0 + b 2)).mp hmem
  have h0S : (0 : Fin 3) ∈ S := hsupp (Finset.mem_coe.mpr (by
    rw [mem_support_iff, map_add, b.repr_self, b.repr_self]; simp))
  have hb0 : b 0 ∈ derivedSeries K (OfMatrix (remark67Matrix K)) 2 :=
    hS ▸ Submodule.subset_span ⟨0, h0S, rfl⟩
  rw [remark67_derivedSeries_two] at hb0
  rcases Submodule.mem_span_singleton.mp hb0 with ⟨a, ha⟩
  have h2 := congrFun ha 2
  have h0 := congrFun ha 0
  simp only [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, add_zero, zero_add, mul_one] at h0 h2
  rw [h2] at h0; exact one_ne_zero h0.symm

theorem remark67_not_isModularLattice (hchar : ringChar K ≠ 2) :
    ¬ IsModularLattice (NonUnitalSubalgebra K (OfMatrix (remark67Matrix K))) := by
  intro hmod
  have : FiniteDimensional K (OfMatrix (remark67Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  have hfin : Module.finrank K (OfMatrix (remark67Matrix K)) = 3 := by
    rw [Module.finrank_eq_card_basis (stdBasis (remark67Matrix K)), Fintype.card_fin]
  have hor := isBasicIdeal_derivedSeries_penultimate_or_last_of_isModularLattice hchar
    (stdBasis (remark67Matrix K)) (isNaturalBasis_stdBasis _)
    ⟨3, remark67_derivedSeries_three K⟩ (remark67_hasMaxSolvabilityIndex K) hmod
  rw [hfin] at hor
  rcases hor with h1 | h2
  · exact remark67_not_isBasicIdeal_derivedSeries_one K h1
  · exact remark67_not_isBasicIdeal_derivedSeries_two K h2

end Remark67

/-! ### 2. Modularity of quotients and Corollary 6.8 -/

section Corollary68

/-- Modularity of the subalgebra lattice is preserved under quotients by two-sided ideals. -/
theorem isModularLattice_idealQuotient {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hmod : IsModularLattice (NonUnitalSubalgebra K A))
    {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    IsModularLattice (NonUnitalSubalgebra K (IdealQuotient hI)) := by
  refine ⟨fun {U} V {W} hUW ↦ ?_⟩
  let e := subalgebraQuotientOrderIso hI
  rw [← e.le_iff_le, map_sup, map_inf, map_sup, map_inf]
  exact Subtype.mk_le_mk.mpr
    (@IsModularLattice.sup_inf_le_assoc_of_le _ _ hmod (e U).1 (e V).1 (e W).1
      (Subtype.mk_le_mk.mp (e.le_iff_le.mpr hUW)))

private def derivedSeriesSubalgebra {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (j : ℕ) : NonUnitalSubalgebra K A where
  carrier := derivedSeries K A j
  mul_mem' {x y} hx hy :=
    derivedSeries_antitone_crit (Nat.le_succ j) (by
      rw [derivedSeries_succ]; exact mul_mem_mulSubmodule hx hy)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r _ hx := (derivedSeries K A j).smul_mem r hx

private theorem isSolvableOfIndex_idealQuotient_eq {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {I J : Submodule K A} (heq : I = J)
    (hI : IsTwoSidedIdealSubmodule K I) (hJ : IsTwoSidedIdealSubmodule K J) {m : ℕ} :
    IsSolvableOfIndex K (IdealQuotient hI) m ↔ IsSolvableOfIndex K (IdealQuotient hJ) m := by
  subst heq; rfl

/-- **Corollary 6.8**: if `A` is a finite-dimensional solvable
evolution algebra over a field `K` (`ringChar K ≠ 2`) with maximum index of solvability and
modular subalgebra lattice, then relative to any natural basis `b₀`, the derived series does not
have two consecutive terms that are not basic ideals. -/
theorem not_two_consecutive_not_isBasicIdeal_derivedSeries_of_isModularLattice
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hmod : IsModularLattice (NonUnitalSubalgebra K A)) (k : ℕ) :
    IsBasicIdeal b₀ (derivedSeries K A k) ∨ IsBasicIdeal b₀ (derivedSeries K A (k + 1)) := by
  classical
  induction hn : Module.finrank K A using Nat.strong_induction_on generalizing A ι with
  | ind n ih =>
    subst hn
    set n := Module.finrank K A
    by_cases hkn : n - 1 ≤ k
    · right
      have hbot : derivedSeries K A (k + 1) = ⊥ := by
        have hbot_n : derivedSeries K A n = ⊥ := by
          have h := hmax.2.1; rwa [Nat.add_sub_cancel] at h
        have hle : n ≤ k + 1 := by
          by_cases hn0 : n = 0 <;> omega
        exact le_bot_iff.mp (hbot_n ▸ derivedSeries_antitone_crit hle)
      rw [hbot]; exact isBasicIdeal_bot b₀
    · by_cases hpen : k = n - 2
      · rw [hpen, show n - 2 + 1 = n - 1 by omega]
        exact isBasicIdeal_derivedSeries_penultimate_or_last_of_isModularLattice
          hchar b₀ hb₀ hsolv hmax hmod
      · have hn3 : 3 ≤ n := by omega
        have hk_lt : k + 1 ≤ n - 2 := by omega
        have hor := isBasicIdeal_derivedSeries_penultimate_or_last_of_isModularLattice
          hchar b₀ hb₀ hsolv hmax hmod
        obtain ⟨m, hm_lo, hm_hi, hm_basic⟩ : ∃ m : ℕ, n - 2 ≤ m ∧ m ≤ n - 1 ∧
            IsBasicIdeal b₀ (derivedSeries K A m) := by
          rcases hor with h2 | h1
          · exact ⟨n - 2, le_rfl, by omega, h2⟩
          · exact ⟨n - 1, by omega, le_rfl, h1⟩
        obtain ⟨hI_ideal, S, hI_span⟩ := (isBasicIdeal_iff b₀ _).mp hm_basic
        let I_span : Submodule K A := Submodule.span K (b₀ '' S)
        have hI_eq : derivedSeries K A m = I_span := hI_span
        have hI_span_ideal : IsTwoSidedIdealSubmodule K I_span := hI_eq ▸ hI_ideal
        let Q := IdealQuotient hI_span_ideal
        have : FiniteDimensional K Q :=
          Module.Finite.of_surjective (idealQuotientMk hI_span_ideal : A →ₗ[K] Q)
            (idealQuotientMk_surjective hI_span_ideal)
        have hm_le_n : m ≤ n := by omega
        have hdim_I : Module.finrank K I_span = n - m := by
          have h := hmax.finrank_derivedSeries hm_le_n
          rw [← hI_eq]; omega
        have hdim_Q : Module.finrank K Q = m := by
          have h := Submodule.finrank_quotient_add_finrank I_span
          change Module.finrank K Q + Module.finrank K I_span = n at h
          omega
        have hQ_lt : Module.finrank K Q < n := by omega
        have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax
          (by omega : 1 ≤ m + 1) (by omega : m + 1 < n + 1) hI_ideal
        have hQ_max : HasMaxSolvabilityIndex K Q := by
          rw [hasMaxSolvabilityIndex_iff, hdim_Q]
          exact (isSolvableOfIndex_idealQuotient_eq hI_eq hI_ideal hI_span_ideal).mp hQ_crit.2
        have hQ_solv : IsSolvable K Q := hQ_max.isSolvable
        have hQ_mod : IsModularLattice (NonUnitalSubalgebra K Q) :=
          isModularLattice_idealQuotient hmod hI_span_ideal
        let q := quotientNaturalBasis b₀ hI_span_ideal
        have hq := isNaturalBasis_quotientNaturalBasis b₀ hb₀ hI_span_ideal
        have hIH := ih (Module.finrank K Q) hQ_lt q hq hQ_solv hQ_max hQ_mod rfl
        have hI_le : ∀ j : ℕ, j ≤ m →
            idealSubalgebra hI_span_ideal ≤ derivedSeriesSubalgebra (K := K) (A := A) j :=
          fun j hj x hx ↦ derivedSeries_antitone_crit hj (hI_eq ▸ hx)
        rcases hIH with hQk | hQk1
        · left
          rw [derivedSeries_idealQuotient_eq_map hI_span_ideal k] at hQk
          exact (isBasicIdeal_quotient_iff b₀ hI_span_ideal (hI_le k (by omega))).mp hQk
        · right
          rw [derivedSeries_idealQuotient_eq_map hI_span_ideal (k + 1)] at hQk1
          exact (isBasicIdeal_quotient_iff b₀ hI_span_ideal (hI_le (k + 1) (by omega))).mp hQk1

end Corollary68

/-! ### 3. Remark 6.9 (`main.tex:826`: literal disproof and sharp counterexample) -/

section Remark69
variable (K : Type*) [Field K]

/-- Literal structure matrix written in **Remark 6.9** (`main.tex:827`):
`e₁² = -e₂² = e₁ + e₂`, `e₃² = e₁ + e₃ + e₄`, `e₄² = -e₂ + e₃ + e₄`. -/
def remark69LiteralMatrix (K : Type*) [Zero K] [One K] [Neg K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => -1 | 1, 1 => -1
    | 2, 0 => 1 | 2, 2 => 1 | 2, 3 => 1
    | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => 1
    | _, _ => 0

private theorem remark69Literal_e0_sq :
    stdBasis (remark69LiteralMatrix K) 0 * stdBasis (remark69LiteralMatrix K) 0 =
      stdBasis (remark69LiteralMatrix K) 0 + stdBasis (remark69LiteralMatrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69LiteralMatrix]

private theorem remark69Literal_e1_sq :
    stdBasis (remark69LiteralMatrix K) 1 * stdBasis (remark69LiteralMatrix K) 1 =
      -stdBasis (remark69LiteralMatrix K) 0 - stdBasis (remark69LiteralMatrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_sub_apply, ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69LiteralMatrix]

private theorem remark69Literal_e2_sq :
    stdBasis (remark69LiteralMatrix K) 2 * stdBasis (remark69LiteralMatrix K) 2 =
      stdBasis (remark69LiteralMatrix K) 0 + stdBasis (remark69LiteralMatrix K) 2 +
        stdBasis (remark69LiteralMatrix K) 3 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69LiteralMatrix]

private theorem remark69Literal_e3_sq :
    stdBasis (remark69LiteralMatrix K) 3 * stdBasis (remark69LiteralMatrix K) 3 =
      -stdBasis (remark69LiteralMatrix K) 1 + stdBasis (remark69LiteralMatrix K) 2 +
        stdBasis (remark69LiteralMatrix K) 3 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69LiteralMatrix]

/-- **Case-1 disproof (`Remark 6.9`, `main.tex:827`)**: under the literal product
`e₄² = -e₂ + e₃ + e₄`, `(2⁻¹) • (e₁ + e₃ + e₄)` is a nonzero idempotent when `ringChar K ≠ 2`,
so the algebra is not solvable (hence does not have maximum index of solvability) and `E²` differs
from `span {e₁, e₂, e₃ + e₄}`. -/
theorem remark69Literal_not_isSolvable (hchar : ringChar K ≠ 2) :
    ¬ IsSolvable K (OfMatrix (remark69LiteralMatrix K)) := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let b := stdBasis (remark69LiteralMatrix K)
  have hb := isNaturalBasis_stdBasis (remark69LiteralMatrix K)
  let v : OfMatrix (remark69LiteralMatrix K) := b 0 + b 2 + b 3
  let u : OfMatrix (remark69LiteralMatrix K) := (2 : K)⁻¹ • v
  have hv_sq : v * v = (2 : K) • v := by
    have hv_exp : v * v = b 0 * b 0 + b 2 * b 2 + b 3 * b 3 := by
      dsimp only [v]
      rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
      simp only [b, hb 0 2 (by decide), hb 0 3 (by decide), hb 2 0 (by decide),
        hb 2 3 (by decide), hb 3 0 (by decide), hb 3 2 (by decide), add_zero, zero_add]
    rw [hv_exp, remark69Literal_e0_sq K, remark69Literal_e2_sq K, remark69Literal_e3_sq K]
    apply ofMatrix_ext; intro j
    fin_cases j <;>
      simp only [v, b, ofMatrix_add_apply, ofMatrix_neg_apply,
        ofMatrix_smul_apply, stdBasis_apply] <;> ring
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0
    simp only [u, v, b, ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_zero_apply,
      stdBasis_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero, mul_one] at h0'
    exact inv_ne_zero h2ne h0'
  have hu_idem : u * u = u := by
    dsimp only [u]
    rw [smul_mul_assoc, mul_smul_comm, hv_sq, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  exact not_isSolvable_of_isNonzeroIdempotent ⟨hu_ne, hu_idem⟩

theorem remark69Literal_derivedSeries_one_ne :
    derivedSeries K (OfMatrix (remark69LiteralMatrix K)) 1 ≠
      Submodule.span K {stdBasis (remark69LiteralMatrix K) 0,
        stdBasis (remark69LiteralMatrix K) 1,
        stdBasis (remark69LiteralMatrix K) 2 + stdBasis (remark69LiteralMatrix K) 3} := by
  intro heq
  let b := stdBasis (remark69LiteralMatrix K)
  have hmem : b 0 ∈ derivedSeries K (OfMatrix (remark69LiteralMatrix K)) 1 := by
    rw [heq]; exact Submodule.subset_span (Set.mem_insert _ _)
  rw [derivedSeries_one, squareSubmodule_eq_span_mul_self b (isNaturalBasis_stdBasis _)] at hmem
  let φ : OfMatrix (remark69LiteralMatrix K) →ₗ[K] K :=
    { toFun := fun x ↦ x 0 - x 1 - x 2
      map_add' := fun x y ↦ by simp only [ofMatrix_add_apply]; ring
      map_smul' := fun c x ↦ by
        simp only [ofMatrix_smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    fin_cases i
    · change φ (b 0 * b 0) = 0
      simp only [φ, b, remark69Literal_e0_sq K, LinearMap.coe_mk, AddHom.coe_mk,
        ofMatrix_add_apply, stdBasis_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring
    · change φ (b 1 * b 1) = 0
      simp only [φ, b, remark69Literal_e1_sq K, LinearMap.coe_mk, AddHom.coe_mk,
        ofMatrix_sub_apply, ofMatrix_neg_apply, stdBasis_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq]; ring
    · change φ (b 2 * b 2) = 0
      simp only [φ, b, remark69Literal_e2_sq K, LinearMap.coe_mk, AddHom.coe_mk,
        ofMatrix_add_apply, stdBasis_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring
    · change φ (b 3 * b 3) = 0
      simp only [φ, b, remark69Literal_e3_sq K, LinearMap.coe_mk, AddHom.coe_mk,
        ofMatrix_add_apply, ofMatrix_neg_apply, stdBasis_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq]; ring
  have h0 := hle hmem
  rw [LinearMap.mem_ker] at h0
  simp [φ, b, stdBasis_apply] at h0

/-- Sharp repaired structure matrix for **Remark 6.9**:
`e₁² = -e₂² = e₁ + e₂`, `e₃² = e₁ + e₃ + e₄`, `e₄² = -e₂ - e₃ - e₄`. -/
def remark69Matrix (K : Type*) [Zero K] [One K] [Neg K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => -1 | 1, 1 => -1
    | 2, 0 => 1 | 2, 2 => 1 | 2, 3 => 1
    | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => -1
    | _, _ => 0

@[simp] theorem remark69Matrix_apply {K : Type*} [Zero K] [One K] [Neg K] (i j : Fin 4) :
    remark69Matrix K i j =
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => -1 | 1, 1 => -1
      | 2, 0 => 1 | 2, 2 => 1 | 2, 3 => 1
      | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => -1
      | _, _ => 0 := by
  dsimp [remark69Matrix]; rfl

private theorem remark69_e0_sq :
    stdBasis (remark69Matrix K) 0 * stdBasis (remark69Matrix K) 0 =
      stdBasis (remark69Matrix K) 0 + stdBasis (remark69Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69Matrix]

private theorem remark69_e1_sq :
    stdBasis (remark69Matrix K) 1 * stdBasis (remark69Matrix K) 1 =
      -stdBasis (remark69Matrix K) 0 - stdBasis (remark69Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_sub_apply, ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69Matrix]

private theorem remark69_e2_sq :
    stdBasis (remark69Matrix K) 2 * stdBasis (remark69Matrix K) 2 =
      stdBasis (remark69Matrix K) 0 + stdBasis (remark69Matrix K) 2 +
        stdBasis (remark69Matrix K) 3 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69Matrix]

private theorem remark69_e3_sq :
    stdBasis (remark69Matrix K) 3 * stdBasis (remark69Matrix K) 3 =
      -stdBasis (remark69Matrix K) 1 - stdBasis (remark69Matrix K) 2 -
        stdBasis (remark69Matrix K) 3 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_sub_apply, ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp [remark69Matrix]

theorem remark69_derivedSeries_one (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark69Matrix K)) 1 =
      Submodule.span K {stdBasis (remark69Matrix K) 0, stdBasis (remark69Matrix K) 1,
        stdBasis (remark69Matrix K) 2 + stdBasis (remark69Matrix K) 3} := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let b := stdBasis (remark69Matrix K)
  rw [derivedSeries_one, squareSubmodule_eq_span_mul_self b (isNaturalBasis_stdBasis _)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · change b 0 * b 0 ∈ _
      rw [remark69_e0_sq K]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (by simp))
    · change b 1 * b 1 ∈ _
      rw [remark69_e1_sq K]
      exact Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (by simp))
    · change b 2 * b 2 ∈ _
      rw [remark69_e2_sq K, add_assoc]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (by simp))
    · change b 3 * b 3 ∈ _
      rw [remark69_e3_sq K]
      have heq : -b 1 - b 2 - b 3 = -(b 1) - (b 2 + b 3) := by abel
      rw [heq]
      exact Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (by simp [b])))
        (Submodule.subset_span (by simp [b]))
  · have hb01 : b 0 + b 1 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      rw [← remark69_e0_sq K]; exact Submodule.subset_span ⟨0, rfl⟩
    have hb0_sub1 : b 0 - b 1 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      have heq : b 0 - b 1 = b 2 * b 2 + b 3 * b 3 := by
        rw [remark69_e2_sq K, remark69_e3_sq K]; abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨2, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
    have hb0 : b 0 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      have heq : b 0 = (2 : K)⁻¹ • ((b 0 + b 1) + (b 0 - b 1)) := by
        have hsum : (b 0 + b 1) + (b 0 - b 1) = (2 : K) • b 0 := by
          rw [two_smul]; abel
        rw [hsum, inv_smul_smul₀ h2ne]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hb01 hb0_sub1)
    have hb1 : b 1 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      have heq : b 1 = (b 0 + b 1) - b 0 := by abel
      rw [heq]; exact Submodule.sub_mem _ hb01 hb0
    rintro _ (rfl | rfl | rfl)
    · exact hb0
    · exact hb1
    · have heq : b 2 + b 3 = b 2 * b 2 - b 0 := by rw [remark69_e2_sq K]; abel
      rw [heq]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨2, rfl⟩) hb0

theorem remark69_derivedSeries_two (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark69Matrix K)) 2 =
      Submodule.span K {stdBasis (remark69Matrix K) 0, stdBasis (remark69Matrix K) 1} := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let E := OfMatrix (remark69Matrix K)
  let b := stdBasis (remark69Matrix K)
  have hb := isNaturalBasis_stdBasis (remark69Matrix K)
  have hb23_sq : (b 2 + b 3) * (b 2 + b 3) = b 0 - b 1 := by
    rw [add_mul, mul_add, mul_add, hb 2 3 (by decide), hb 3 2 (by decide),
      remark69_e2_sq K, remark69_e3_sq K]; abel
  have h0_23 : b 0 * (b 2 + b 3) = 0 := by
    rw [mul_add, hb 0 2 (by decide), hb 0 3 (by decide), add_zero]
  have h1_23 : b 1 * (b 2 + b 3) = 0 := by
    rw [mul_add, hb 1 2 (by decide), hb 1 3 (by decide), add_zero]
  rw [show derivedSeries K E 2 = derivedSeries K E (1 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 1), remark69_derivedSeries_one K hchar]
  refine le_antisymm (mulSubmodule_le_iff.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx y hy
    rcases Submodule.mem_span_insert.mp hx with ⟨a₁, x', hx', rfl⟩
    rcases Submodule.mem_span_pair.mp hx' with ⟨b₁, c₁, rfl⟩
    rcases Submodule.mem_span_insert.mp hy with ⟨a₂, y', hy', rfl⟩
    rcases Submodule.mem_span_pair.mp hy' with ⟨b₂, c₂, rfl⟩
    have hmul : (a₁ • b 0 + (b₁ • b 1 + c₁ • (b 2 + b 3))) *
        (a₂ • b 0 + (b₂ • b 1 + c₂ • (b 2 + b 3))) =
        (a₁ * a₂) • (b 0 + b 1) + (b₁ * b₂) • (-b 0 - b 1) + (c₁ * c₂) • (b 0 - b 1) := by
      rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
      simp only [smul_mul_assoc]
      simp only [mul_smul_comm]
      simp only [smul_smul, b, hb 0 1 (by decide), hb 1 0 (by decide), h0_23, h1_23,
        hb.comm (stdBasis (remark69Matrix K) 2 + stdBasis (remark69Matrix K) 3)
          (stdBasis (remark69Matrix K) 0),
        hb.comm (stdBasis (remark69Matrix K) 2 + stdBasis (remark69Matrix K) 3)
          (stdBasis (remark69Matrix K) 1),
        hb23_sq, remark69_e0_sq K, remark69_e1_sq K]
      module
    rw [hmul]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (by simp [b]))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (by simp [b])))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (by simp [b]))))
  · let M1 := Submodule.span K {b 0, b 1, b 2 + b 3}
    have hb01 : b 0 + b 1 ∈ mulSubmodule K M1 M1 := by
      rw [← remark69_e0_sq K]
      exact mul_mem_mulSubmodule (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert _ _))
    have hb0_sub1 : b 0 - b 1 ∈ mulSubmodule K M1 M1 := by
      rw [← hb23_sq]
      exact mul_mem_mulSubmodule
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have hb0 : b 0 ∈ mulSubmodule K M1 M1 := by
      have heq : b 0 = (2 : K)⁻¹ • ((b 0 + b 1) + (b 0 - b 1)) := by
        have hsum : (b 0 + b 1) + (b 0 - b 1) = (2 : K) • b 0 := by rw [two_smul]; abel
        rw [hsum, inv_smul_smul₀ h2ne]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hb01 hb0_sub1)
    rintro _ (rfl | rfl)
    · exact hb0
    · exact Eq.ndrec (motive := fun x ↦ x ∈ mulSubmodule K M1 M1)
        (Submodule.sub_mem _ hb01 hb0) (by abel : (b 0 + b 1) - b 0 = b 1)

theorem remark69_derivedSeries_three (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark69Matrix K)) 3 =
      Submodule.span K {stdBasis (remark69Matrix K) 0 + stdBasis (remark69Matrix K) 1} := by
  let E := OfMatrix (remark69Matrix K)
  let b := stdBasis (remark69Matrix K)
  have hb := isNaturalBasis_stdBasis (remark69Matrix K)
  rw [show derivedSeries K E 3 = derivedSeries K E (2 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 2), remark69_derivedSeries_two K hchar]
  refine le_antisymm (mulSubmodule_le_iff.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx y hy
    rcases Submodule.mem_span_pair.mp hx with ⟨a₁, b₁, rfl⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨a₂, b₂, rfl⟩
    have hmul : (a₁ • b 0 + b₁ • b 1) * (a₂ • b 0 + b₂ • b 1) =
        (a₁ * a₂ - b₁ * b₂) • (b 0 + b 1) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hb 0 1 (by decide),
        hb 1 0 (by decide), remark69_e0_sq K, remark69_e1_sq K]
      module
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    rw [← remark69_e0_sq K]
    exact mul_mem_mulSubmodule (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert _ _))

theorem remark69_derivedSeries_four (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark69Matrix K)) 4 = ⊥ := by
  let E := OfMatrix (remark69Matrix K)
  let b := stdBasis (remark69Matrix K)
  have hb := isNaturalBasis_stdBasis (remark69Matrix K)
  have hsq0 : (b 0 + b 1) * (b 0 + b 1) = 0 := by
    rw [add_mul, mul_add, mul_add, hb 0 1 (by decide), hb 1 0 (by decide),
      remark69_e0_sq K, remark69_e1_sq K]; abel
  rw [show derivedSeries K E 4 = derivedSeries K E (3 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 3), remark69_derivedSeries_three K hchar,
    eq_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [smul_mul_assoc, mul_smul_comm, hsq0, smul_zero, smul_zero, Submodule.mem_bot]

theorem remark69_hasMaxSolvabilityIndex (hchar : ringChar K ≠ 2) :
    HasMaxSolvabilityIndex K (OfMatrix (remark69Matrix K)) := by
  have hfin : Module.finrank K (OfMatrix (remark69Matrix K)) = 4 := by
    rw [Module.finrank_eq_card_basis (stdBasis (remark69Matrix K)), Fintype.card_fin]
  rw [hasMaxSolvabilityIndex_iff, hfin]
  refine ⟨by omega, remark69_derivedSeries_four K hchar, fun _ h3 ↦ ?_⟩
  have hmem : stdBasis (remark69Matrix K) 0 + stdBasis (remark69Matrix K) 1 ∈
      derivedSeries K (OfMatrix (remark69Matrix K)) 3 := by
    rw [remark69_derivedSeries_three K hchar]; exact Submodule.subset_span rfl
  rw [h3, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  simp [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at h0

theorem remark69_not_two_consecutive_not_isBasicIdeal (hchar : ringChar K ≠ 2) (k : ℕ) :
    IsBasicIdeal (stdBasis (remark69Matrix K))
        (derivedSeries K (OfMatrix (remark69Matrix K)) k) ∨
      IsBasicIdeal (stdBasis (remark69Matrix K))
        (derivedSeries K (OfMatrix (remark69Matrix K)) (k + 1)) := by
  let b := stdBasis (remark69Matrix K)
  have hb := isNaturalBasis_stdBasis (remark69Matrix K)
  rcases k with _ | _ | _ | k'
  · left; rw [derivedSeries_zero]; exact isBasicIdeal_top b
  · right
    rw [remark69_derivedSeries_two K hchar]
    have hsp : Submodule.span K {b 0, b 1} = Submodule.span K (b '' ({0, 1} : Set (Fin 4))) := by
      simp [Set.image_insert_eq]
    rw [hsp]
    refine isBasicIdeal_span_image_of_closed b hb fun i hi ↦ ?_
    rcases hi with rfl | rfl <;> rw [← hsp]
    · rw [remark69_e0_sq K]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (by simp [b]))
    · rw [remark69_e1_sq K]
      exact Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (by simp [b]))
  · left
    rw [remark69_derivedSeries_two K hchar]
    have hsp : Submodule.span K {b 0, b 1} = Submodule.span K (b '' ({0, 1} : Set (Fin 4))) := by
      simp [Set.image_insert_eq]
    rw [hsp]
    refine isBasicIdeal_span_image_of_closed b hb fun i hi ↦ ?_
    rcases hi with rfl | rfl <;> rw [← hsp]
    · rw [remark69_e0_sq K]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (by simp [b]))
    · rw [remark69_e1_sq K]
      exact Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (by simp [b]))
  · right
    have hbot : derivedSeries K (OfMatrix (remark69Matrix K)) (k' + 3 + 1) = ⊥ :=
      le_bot_iff.mp ((remark69_derivedSeries_four K hchar) ▸
        derivedSeries_antitone_crit (by omega : 4 ≤ k' + 3 + 1))
    rw [hbot]; exact isBasicIdeal_bot b

/-- First non-quasi-ideal subalgebra `\mathcal{E}_1 = \spa\{e_1 - e_2, e_3 + e_4\}`
in **Remark 6.9**. -/
noncomputable def remark69Subalg1 :
    NonUnitalSubalgebra K (OfMatrix (remark69Matrix K)) where
  carrier := Submodule.span K
    {stdBasis (remark69Matrix K) 0 - stdBasis (remark69Matrix K) 1,
     stdBasis (remark69Matrix K) 2 + stdBasis (remark69Matrix K) 3}
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r _ hx := Submodule.smul_mem _ r hx
  mul_mem' {x y} hx hy := by
    let b := stdBasis (remark69Matrix K)
    have hb := isNaturalBasis_stdBasis (remark69Matrix K)
    rcases Submodule.mem_span_pair.mp hx with ⟨a₁, c₁, rfl⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨a₂, c₂, rfl⟩
    have hmul : (a₁ • (b 0 - b 1) + c₁ • (b 2 + b 3)) *
        (a₂ • (b 0 - b 1) + c₂ • (b 2 + b 3)) = (c₁ * c₂) • (b 0 - b 1) := by
      have h01_sq : (b 0 - b 1) * (b 0 - b 1) = 0 := by
        rw [sub_mul, mul_sub, mul_sub, hb 0 1 (by decide), hb 1 0 (by decide),
          remark69_e0_sq K, remark69_e1_sq K]; abel
      have h23_sq : (b 2 + b 3) * (b 2 + b 3) = b 0 - b 1 := by
        rw [add_mul, mul_add, mul_add, hb 2 3 (by decide), hb 3 2 (by decide),
          remark69_e2_sq K, remark69_e3_sq K]; abel
      have h01_23 : (b 0 - b 1) * (b 2 + b 3) = 0 := by
        rw [sub_mul, mul_add, mul_add, hb 0 2 (by decide), hb 0 3 (by decide),
          hb 1 2 (by decide), hb 1 3 (by decide), add_zero, sub_zero]
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc]
      simp only [mul_smul_comm]
      simp only [smul_smul, h01_sq, h01_23, hb.comm (b 2 + b 3) (b 0 - b 1), h23_sq]
      module
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))

@[simp] theorem remark69Subalg1_toSubmodule :
    (remark69Subalg1 K).toSubmodule =
      Submodule.span K
        {stdBasis (remark69Matrix K) 0 - stdBasis (remark69Matrix K) 1,
         stdBasis (remark69Matrix K) 2 + stdBasis (remark69Matrix K) 3} := by
  rfl

/-- Second non-quasi-ideal subalgebra `\mathcal{E}_2 = \spa\{e_1 - e_2, e_3 - e_4\}`
in **Remark 6.9**. -/
noncomputable def remark69Subalg2 :
    NonUnitalSubalgebra K (OfMatrix (remark69Matrix K)) where
  carrier := Submodule.span K
    {stdBasis (remark69Matrix K) 0 - stdBasis (remark69Matrix K) 1,
     stdBasis (remark69Matrix K) 2 - stdBasis (remark69Matrix K) 3}
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r _ hx := Submodule.smul_mem _ r hx
  mul_mem' {x y} hx hy := by
    let b := stdBasis (remark69Matrix K)
    have hb := isNaturalBasis_stdBasis (remark69Matrix K)
    rcases Submodule.mem_span_pair.mp hx with ⟨a₁, c₁, rfl⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨a₂, c₂, rfl⟩
    have hmul : (a₁ • (b 0 - b 1) + c₁ • (b 2 - b 3)) *
        (a₂ • (b 0 - b 1) + c₂ • (b 2 - b 3)) = (c₁ * c₂) • (b 0 - b 1) := by
      have h01_sq : (b 0 - b 1) * (b 0 - b 1) = 0 := by
        rw [sub_mul, mul_sub, mul_sub, hb 0 1 (by decide), hb 1 0 (by decide),
          remark69_e0_sq K, remark69_e1_sq K]; abel
      have h23_sq : (b 2 - b 3) * (b 2 - b 3) = b 0 - b 1 := by
        rw [sub_mul, mul_sub, mul_sub, hb 2 3 (by decide), hb 3 2 (by decide),
          remark69_e2_sq K, remark69_e3_sq K]; abel
      have h01_23 : (b 0 - b 1) * (b 2 - b 3) = 0 := by
        rw [sub_mul, mul_sub, mul_sub, hb 0 2 (by decide), hb 0 3 (by decide),
          hb 1 2 (by decide), hb 1 3 (by decide), sub_zero, sub_zero]
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc]
      simp only [mul_smul_comm]
      simp only [smul_smul, h01_sq, h01_23, hb.comm (b 2 - b 3) (b 0 - b 1), h23_sq]
      module
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))

theorem remark69_sup_subalgebras_eq_top (hchar : ringChar K ≠ 2) :
    remark69Subalg1 K ⊔ remark69Subalg2 K = ⊤ := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let b := stdBasis (remark69Matrix K)
  let S := remark69Subalg1 K ⊔ remark69Subalg2 K
  have h23_add : b 2 + b 3 ∈ S :=
    NonUnitalAlgebra.mem_sup_left (Submodule.subset_span (by simp [b]))
  have h23_sub : b 2 - b 3 ∈ S :=
    NonUnitalAlgebra.mem_sup_right (Submodule.subset_span (by simp [b]))
  have hb2 : b 2 ∈ S := by
    have heq : b 2 = (2 : K)⁻¹ • ((b 2 + b 3) + (b 2 - b 3)) := by
      have hsum : (b 2 + b 3) + (b 2 - b 3) = (2 : K) • b 2 := by rw [two_smul]; abel
      rw [hsum, inv_smul_smul₀ h2ne]
    rw [heq]; exact S.smul_mem _ (S.add_mem h23_add h23_sub)
  have hb3 : b 3 ∈ S := by
    have heq : b 3 = (b 2 + b 3) - b 2 := by abel
    rw [heq]; exact S.sub_mem h23_add hb2
  have hb0 : b 0 ∈ S := by
    have heq : b 0 = b 2 * b 2 - (b 2 + b 3) := by rw [remark69_e2_sq K]; abel
    rw [heq]; exact S.sub_mem (S.mul_mem hb2 hb2) h23_add
  have hb1 : b 1 ∈ S := by
    have h01 : b 0 - b 1 ∈ S :=
      NonUnitalAlgebra.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
    have heq : b 1 = b 0 - (b 0 - b 1) := by abel
    rw [heq]; exact S.sub_mem hb0 h01
  rw [eq_top_iff]; intro x _
  have hx_eq : x = ∑ i : Fin 4, x i • b i := ofMatrix_ext fun r ↦ by
    rw [ofMatrix_sum_apply, Fin.sum_univ_four]
    fin_cases r <;> simp [ofMatrix_smul_apply, b, stdBasis_apply]
  rw [hx_eq]
  exact S.sum_mem fun i _ ↦ S.smul_mem _ (by fin_cases i <;> assumption)

theorem remark69_not_isQuasiIdeal_subalg1 (hchar : ringChar K ≠ 2) :
    ¬ IsQuasiIdeal K (remark69Subalg1 K) := by
  intro hqi
  let b := stdBasis (remark69Matrix K)
  have hb0_mem : b 0 ∈ (remark69Subalg1 K).toSubmodule ⊔ (remark69Subalg2 K).toSubmodule := by
    rw [← (isQuasiIdeal_iff K _).mp hqi (remark69Subalg2 K),
      remark69_sup_subalgebras_eq_top K hchar]
    trivial
  rcases Submodule.mem_sup.mp hb0_mem with ⟨u, hu, v, hv, huv⟩
  rcases Submodule.mem_span_pair.mp hu with ⟨a₁, c₁, rfl⟩
  rcases Submodule.mem_span_pair.mp hv with ⟨a₂, c₂, rfl⟩
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero,
    sub_zero, zero_sub, mul_neg] at h0 h1
  have h10 : (1 : K) = 0 := by linear_combination -h0 - h1
  exact one_ne_zero h10

theorem remark69_not_isModularLattice (hchar : ringChar K ≠ 2) :
    ¬ IsModularLattice (NonUnitalSubalgebra K (OfMatrix (remark69Matrix K))) := by
  intro hmod
  have : FiniteDimensional K (OfMatrix (remark69Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  have hqi := ((isModularLattice_subalgebra_tfae K (OfMatrix (remark69Matrix K))
    (remark69_hasMaxSolvabilityIndex K hchar).isSolvable).out 1 3).mp hmod
  exact remark69_not_isQuasiIdeal_subalg1 K hchar (hqi (remark69Subalg1 K))

end Remark69

end Papers.arxiv_2502_05619
end
