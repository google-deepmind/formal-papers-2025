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

public import PaperLib.Algebra.EvolutionAlgebra.SubalgebraLattice
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Families of Solvable Evolution Algebras

Formalization of Section 2.1 of Ladra, Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra
lattice of solvable evolution algebras* (`arXiv:2502.05619`, lines 170–220):

1. **One-dimensional derived family $\mathcal{E}_k(\lambda_1, \dots, \lambda_n)$
   (`\eqref{def:solv_1}`)**: `solvableOneDimDerivedMatrix`, `solvableOneDimDerived`, basis
   multiplication, one-dimensionality of the derived subalgebra when `∃ i, lam i ≠ 0`, and
   metabelian solvability (`A^{(2)} = ⊥`) when `∑ j with j.val < k, lam j = 0`.
2. **Nilpotent vs. non-nilpotent dichotomy (`[CGOT_13, Remark 2.6]`)**:
   `isNilpotent_solvableOneDimDerived_iff` and rescaled normal form
   `exists_algEquiv_solvableOneDimDerived_first_eq_one` with `lam' 0 = 1`.
3. **Classification when $\dim \mathcal{E}^{(2)} = 1$ and $\mathcal{E}^{(3)} = 0$
   (`[CGOT_13, Proposition 2.5]`)**:
   `exists_algEquiv_solvableOneDimDerived_of_finrank_derivedSeries_one`.
4. **Block lower-triangular family $\mathcal{F}(\mathcal{E}_1, \dots, \mathcal{E}_r)$
   (`Definition 2.2`)**: `solvableBlockDiagMatrix`,
   `solvableBlockLowerMatrix`, `InSolvableBlockFamily`, basic-ideal block sum, nilpotency of the
   quotient, and solvability (`InSolvableBlockFamily.isSolvable`).
5. **Dropping nilpotent blocks (`Lemma 2.3`) & arbitrary solvability
   index family**: `inSolvableBlockFamily_drop_nilpotent`, `arbitrarySolvabilityIndexMatrix`,
   `inSolvableBlockFamily_arbitrarySolvabilityIndex`, `not_isNilpotent_arbitrarySolvabilityIndex`,
   and `isSolvableOfIndex_arbitrarySolvabilityIndex`.
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Family `E_k(λ₁, …, λₙ)` (`\eqref{def:solv_1}`) -/

section OneDimDerived

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi => simp [Finset.sum_insert hi]

/-- Structure matrix of the evolution algebra `E_k(λ₁, …, λₙ)` with `eᵢ² = λᵢ (e₁ + … + eₖ)`. -/
@[expose] def solvableOneDimDerivedMatrix {K : Type*} [Zero K] {n : ℕ}
    (k : ℕ) (_hk : 1 ≤ k) (_hkn : k ≤ n) (lam : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if j.val < k then lam i else 0

theorem solvableOneDimDerivedMatrix_def {K : Type*} [Zero K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    solvableOneDimDerivedMatrix k hk hkn lam =
      Matrix.of fun i j ↦ if j.val < k then lam i else 0 := rfl

@[simp] theorem solvableOneDimDerivedMatrix_apply {K : Type*} [Zero K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) (i j : Fin n) :
    solvableOneDimDerivedMatrix k hk hkn lam i j = if j.val < k then lam i else 0 := rfl

/-- The `n`-dimensional evolution algebra `E_k(λ₁, …, λₙ)` (`\eqref{def:solv_1}`). -/
abbrev solvableOneDimDerived {K : Type*} [Zero K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) : Type _ :=
  OfMatrix (solvableOneDimDerivedMatrix k hk hkn lam)

/-- The canonical spanning vector `w = ∑_{j < k} eⱼ` of `E_k(λ₁, …, λₙ)²`. -/
@[expose] noncomputable def solvableOneDimDerivedSpanVec {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    solvableOneDimDerived k hk hkn lam :=
  ∑ j : Fin n, if j.val < k then stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) j else 0

theorem solvableOneDimDerivedSpanVec_def {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    solvableOneDimDerivedSpanVec k hk hkn lam =
      ∑ j : Fin n, if j.val < k then stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) j else 0 :=
  rfl

@[simp] theorem solvableOneDimDerivedSpanVec_apply {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) (l : Fin n) :
    solvableOneDimDerivedSpanVec k hk hkn lam l = if l.val < k then 1 else 0 := by
  rw [solvableOneDimDerivedSpanVec_def, ofMatrix_sum_apply]
  by_cases hl : l.val < k
  · rw [Finset.sum_eq_single l]
    · simp only [hl, stdBasis_apply, ↓reduceIte]
    · intro j _ hjl
      by_cases hj : j.val < k
      · simp only [hj, stdBasis_apply, Ne.symm hjl, ↓reduceIte]
      · simp only [hj, ite_false]; exact ofMatrix_zero_apply _ l
    · intro hmem; exact (hmem (Finset.mem_univ l)).elim
  · simp only [hl, ite_false]
    refine Finset.sum_eq_zero (M := K) fun j _ ↦ ?_
    by_cases hj : j.val < k
    · have hlj : l ≠ j := fun h ↦ hl (h ▸ hj)
      simp only [hj, stdBasis_apply, hlj, ↓reduceIte]
    · simp only [hj, ite_false]; exact ofMatrix_zero_apply _ l

theorem solvableOneDimDerivedSpanVec_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    solvableOneDimDerivedSpanVec k hk hkn lam ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, by omega⟩
  rw [solvableOneDimDerivedSpanVec_apply, ofMatrix_zero_apply] at hval
  simp [show 0 < k by omega] at hval

/-- Basis multiplication law `eᵢ² = λᵢ (e₁ + … + eₖ)` in `E_k(λ₁, …, λₙ)`. -/
@[simp] theorem solvableOneDimDerived_stdBasis_mul_self {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) (i : Fin n) :
    stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) i *
      stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) i =
    lam i • ∑ j : Fin n, if j.val < k then
      stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) j else 0 := by
  funext l
  rw [stdBasis_mul_self, solvableOneDimDerivedMatrix_apply, ofMatrix_smul_apply,
    ← solvableOneDimDerivedSpanVec_def, solvableOneDimDerivedSpanVec_apply]
  by_cases hl : l.val < k <;> simp [hl]

theorem solvableOneDimDerivedSpanVec_mul_self {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    solvableOneDimDerivedSpanVec k hk hkn lam * solvableOneDimDerivedSpanVec k hk hkn lam =
      (∑ j : Fin n with j.val < k, lam j) • solvableOneDimDerivedSpanVec k hk hkn lam := by
  funext l
  rw [ofMatrix_mul_apply, ofMatrix_smul_apply, solvableOneDimDerivedSpanVec_apply]
  by_cases hl : l.val < k
  · simp only [hl, ite_true, mul_one, solvableOneDimDerivedMatrix_apply,
      solvableOneDimDerivedSpanVec_apply]
    have hterm : ∀ i : Fin n,
        lam i * ((if i.val < k then (1 : K) else 0) * (if i.val < k then 1 else 0)) =
          if i.val < k then lam i else 0 := fun i ↦ by
      by_cases hi : i.val < k <;> simp [hi]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
  · simp only [hl, ite_false, mul_zero, solvableOneDimDerivedMatrix_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp

theorem squareSubmodule_solvableOneDimDerived_le {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    squareSubmodule K (solvableOneDimDerived k hk hkn lam) ≤
      Submodule.span K {solvableOneDimDerivedSpanVec k hk hkn lam} := by
  rw [squareSubmodule_eq_span_mul_self (stdBasis _) (isNaturalBasis_stdBasis _),
    Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [solvableOneDimDerived_stdBasis_mul_self, ← solvableOneDimDerivedSpanVec_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem squareSubmodule_solvableOneDimDerived_eq {K : Type*} [Field K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) (hlam : ∃ i, lam i ≠ 0) :
    squareSubmodule K (solvableOneDimDerived k hk hkn lam) =
      Submodule.span K {solvableOneDimDerivedSpanVec k hk hkn lam} := by
  refine le_antisymm (squareSubmodule_solvableOneDimDerived_le k hk hkn lam)
    (Submodule.span_le.mpr ?_)
  rintro _ rfl
  obtain ⟨i, hi⟩ := hlam
  have hmem : stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) i *
      stdBasis (solvableOneDimDerivedMatrix k hk hkn lam) i ∈
      squareSubmodule K (solvableOneDimDerived k hk hkn lam) :=
    mul_mem_squareSubmodule _ _
  rw [solvableOneDimDerived_stdBasis_mul_self, ← solvableOneDimDerivedSpanVec_def] at hmem
  have hsmul := (squareSubmodule K (solvableOneDimDerived k hk hkn lam)).smul_mem (lam i)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at hsmul

/-- When at least one `λᵢ ≠ 0`, `dim E_k(λ₁, …, λₙ)² = 1`. -/
theorem finrank_squareSubmodule_solvableOneDimDerived {K : Type*} [Field K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) (hlam : ∃ i, lam i ≠ 0) :
    Module.finrank K (squareSubmodule K (solvableOneDimDerived k hk hkn lam)) = 1 := by
  rw [squareSubmodule_solvableOneDimDerived_eq k hk hkn lam hlam]
  exact finrank_span_singleton (solvableOneDimDerivedSpanVec_ne_zero k hk hkn lam)

/-- When `∑_{j < k} λⱼ = 0`, the second derived subalgebra `E_k(λ₁, …, λₙ)^{(2)} = 0`. -/
theorem derivedSeries_two_solvableOneDimDerived_eq_bot {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin n with j.val < k, lam j = 0) :
    derivedSeries K (solvableOneDimDerived k hk hkn lam) 2 = ⊥ := by
  rw [derivedSeries_succ, derivedSeries_one, ← le_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp
    (squareSubmodule_solvableOneDimDerived_le k hk hkn lam hx) with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp
    (squareSubmodule_solvableOneDimDerived_le k hk hkn lam hy) with ⟨b, rfl⟩
  rw [smul_mul_assoc, mul_smul_comm, solvableOneDimDerivedSpanVec_mul_self, hsum, zero_smul,
    smul_zero, smul_zero, Submodule.mem_bot]

/-- Every `E_k(λ₁, …, λₙ)` with `∑_{j < k} λⱼ = 0` is solvable. -/
theorem isSolvable_solvableOneDimDerived {K : Type*} [CommRing K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin n with j.val < k, lam j = 0) :
    IsSolvable K (solvableOneDimDerived k hk hkn lam) :=
  ⟨2, derivedSeries_two_solvableOneDimDerived_eq_bot k hk hkn lam hsum⟩

end OneDimDerived

/-! ### 2. Nilpotent vs. non-nilpotent dichotomy (`[CGOT_13, Remark 2.6]`) -/

section Dichotomy

/-- `[CGOT_13, Remark 2.6]`: `E_k(λ₁, …, λₙ)` is nilpotent iff `λⱼ = 0` for all `j < k`. -/
theorem isNilpotent_solvableOneDimDerived_iff {K : Type*} [Field K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K) :
    IsNilpotent K (solvableOneDimDerived k hk hkn lam) ↔
      ∀ j : Fin n, j.val < k → lam j = 0 := by
  rw [isNilpotent_iff_isAcyclic (stdBasis _) (isNaturalBasis_stdBasis _), Digraph.isAcyclic_iff]
  constructor
  · intro hacyc j hj
    by_contra hlam
    apply hacyc j
    refine Relation.TransGen.single ?_
    rw [assocDigraph_adj, structureMatrix_stdBasis, solvableOneDimDerivedMatrix_apply]
    simpa [hj] using hlam
  · intro hall j hj
    have hstep : ∀ a b : Fin n,
        Relation.TransGen (assocDigraph (stdBasis (solvableOneDimDerivedMatrix k hk hkn lam))).Adj
          a b → b.val < k ∧ lam a ≠ 0 := by
      intro a b hab
      induction hab with
      | @single c hac =>
        rw [assocDigraph_adj, structureMatrix_stdBasis, solvableOneDimDerivedMatrix_apply] at hac
        by_cases hc : c.val < k
        · exact ⟨hc, by simpa [hc] using hac⟩
        · simp [hc] at hac
      | @tail c d _ hcd ih =>
        rw [assocDigraph_adj, structureMatrix_stdBasis, solvableOneDimDerivedMatrix_apply] at hcd
        by_cases hd : d.val < k
        · exact ⟨hd, ih.2⟩
        · simp [hd] at hcd
    obtain ⟨hjk, hlamj⟩ := hstep j j hj
    exact hlamj (hall j hjk)

/-- `[CGOT_13, Remark 2.6]`: if `λⱼ ≠ 0` for some `j < k`, then `E_k(λ₁, …, λₙ)` is isomorphic
to `E_k(λ'₁, …, λ'ₙ)` with `λ'₀ = 1`. -/
theorem exists_algEquiv_solvableOneDimDerived_first_eq_one {K : Type*} [Field K] {n : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin n with j.val < k, lam j = 0)
    (hpos : ∃ j : Fin n, j.val < k ∧ lam j ≠ 0) :
    ∃ lam' : Fin n → K,
      lam' ⟨0, by omega⟩ = 1 ∧
      (∑ j : Fin n with j.val < k, lam' j = 0) ∧
      Nonempty (solvableOneDimDerived k hk hkn lam ≃ₙₐ[K] solvableOneDimDerived k hk hkn lam') := by
  obtain ⟨j₀, hj₀_lt, hlam₀⟩ := hpos
  let i₀ : Fin n := ⟨0, by omega⟩
  let σ : Fin n ≃ Fin n := Equiv.swap i₀ j₀
  have hσ_lt : ∀ l : Fin n, (σ l).val < k ↔ l.val < k := by
    intro l
    dsimp [σ]
    by_cases hl0 : l = i₀
    · subst hl0; simp [hj₀_lt, i₀, show 0 < k by omega]
    · by_cases hlj : l = j₀
      · subst hlj; simp [hj₀_lt, i₀, show 0 < k by omega]
      · simp [Equiv.swap_apply_of_ne_of_ne hl0 hlj]
  let lam' : Fin n → K := fun i ↦ (lam j₀)⁻¹ * lam (σ i)
  refine ⟨lam', ?_, ?_, ⟨?_⟩⟩
  · dsimp [lam', σ, i₀]
    rw [Equiv.swap_apply_left, inv_mul_cancel₀ hlam₀]
  · have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < k).map σ.toEmbedding =
        Finset.univ.filter fun j : Fin n ↦ j.val < k := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      refine ⟨?_, fun hx ↦ ⟨σ.symm x, (hσ_lt (σ.symm x)).mp (by simpa using hx),
        σ.apply_symm_apply x⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact (hσ_lt y).mpr hy
    calc
      ∑ j : Fin n with j.val < k, lam' j
        = (lam j₀)⁻¹ * ∑ j : Fin n with j.val < k, lam (σ j) := by
          dsimp [lam']; rw [Finset.mul_sum]
      _ = (lam j₀)⁻¹ * ∑ x ∈ (Finset.univ.filter fun j : Fin n ↦ j.val < k).map σ.toEmbedding,
            lam x := by rw [Finset.sum_map]; rfl
      _ = (lam j₀)⁻¹ * ∑ x : Fin n with x.val < k, lam x := by rw [hfilt]
      _ = 0 := by rw [hsum, mul_zero]
  · exact
      { toFun := fun x j ↦ lam j₀ * x (σ j)
        invFun := fun y i ↦ (lam j₀)⁻¹ * y (σ i)
        left_inv := fun x ↦ funext fun i ↦ by
          dsimp [σ]
          rw [Equiv.swap_apply_self, inv_mul_cancel_left₀ hlam₀]
        right_inv := fun y ↦ funext fun j ↦ by
          dsimp [σ]
          rw [Equiv.swap_apply_self, mul_inv_cancel_left₀ hlam₀]
        map_add' := fun x y ↦ funext fun j ↦ by
          change lam j₀ * (x (σ j) + y (σ j)) = lam j₀ * x (σ j) + lam j₀ * y (σ j); ring
        map_smul' := fun r x ↦ funext fun j ↦ by
          change lam j₀ * (r * x (σ j)) = r * (lam j₀ * x (σ j)); ring
        map_mul' := fun x y ↦ funext fun l ↦ by
          change lam j₀ * ∑ i : Fin n, (if (σ l).val < k then lam i else 0) * (x i * y i) =
            ∑ i' : Fin n, (if l.val < k then lam' i' else 0) *
              ((lam j₀ * x (σ i')) * (lam j₀ * y (σ i')))
          rw [Finset.mul_sum, ← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          by_cases hl : l.val < k
          · have hsl : (σ l).val < k := (hσ_lt l).mpr hl
            simp only [hl, hsl, ite_true, lam']
            calc
              lam j₀ * (lam (σ i') * (x (σ i') * y (σ i')))
                = (lam j₀ * (lam j₀)⁻¹) *
                    (lam j₀ * (lam (σ i') * (x (σ i') * y (σ i')))) := by
                  rw [mul_inv_cancel₀ hlam₀, one_mul]
              _ = ((lam j₀)⁻¹ * lam (σ i')) *
                    ((lam j₀ * x (σ i')) * (lam j₀ * y (σ i'))) := by ring
          · have hsl : ¬ (σ l).val < k := mt (hσ_lt l).mp hl
            simp [hl, hsl] }

end Dichotomy

/-! ### 3. Classification when `dim E^{(2)} = 1` and `E^{(3)} = 0` (`[CGOT_13, Proposition 2.5]`) -/

section Classification

/-- `[CGOT_13, Proposition 2.5]`: a finite-dimensional evolution algebra `A` with `dim A² = 1`
satisfies `A^{(2)} = 0` iff `A ≃ₙₐ[K] E_k(λ₁, …, λₙ)` for some `1 ≤ k ≤ n` and `λ` with
`∃ j, λⱼ ≠ 0` and `∑_{j < k} λⱼ = 0`. -/
theorem exists_algEquiv_solvableOneDimDerived_of_finrank_derivedSeries_one
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (_hchar : ringChar K ≠ 2) (hEvo : IsEvolutionAlgebra K A) [FiniteDimensional K A]
    (hdim1 : Module.finrank K (derivedSeries K A 1) = 1) :
    derivedSeries K A 2 = ⊥ ↔
      ∃ (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : Fin n → K),
        (∃ j, lam j ≠ 0) ∧
        (∑ j : Fin n with j.val < k, lam j = 0) ∧
        Nonempty (A ≃ₙₐ[K] solvableOneDimDerived k hk hkn lam) := by
  constructor
  · intro hder2
    obtain ⟨s, b₀, hb₀⟩ := hEvo
    have : Finite s := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
    have : Fintype s := Fintype.ofFinite s
    let n := Fintype.card s
    let b : Module.Basis (Fin n) K A := b₀.reindex (Fintype.equivFin s)
    have hb : IsNaturalBasis b := fun i j hij ↦ by
      simp only [b, Module.Basis.reindex_apply]
      exact hb₀ _ _ fun heq ↦ hij ((Fintype.equivFin s).symm.injective heq)
    rw [derivedSeries_one] at hdim1
    obtain ⟨w₀, hw₀_ne, hw₀_span⟩ := finrank_eq_one_iff'.mp hdim1
    let w : A := w₀.1
    have hw_mem : w ∈ squareSubmodule K A := w₀.2
    have hw_ne : w ≠ 0 := fun h0 ↦ hw₀_ne (Subtype.ext h0)
    have hsq_eq : squareSubmodule K A = Submodule.span K {w} := by
      refine le_antisymm (fun x hx ↦ ?_)
        ((Submodule.span_singleton_le_iff_mem w (squareSubmodule K A)).mpr hw_mem)
      obtain ⟨c, hc⟩ := hw₀_span ⟨x, hx⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    have hlam_ex : ∀ i : Fin n, ∃ c : K, c • w = b i * b i := fun i ↦
      Submodule.mem_span_singleton.mp (hsq_eq ▸ mul_mem_squareSubmodule (b i) (b i))
    let lam₀ : Fin n → K := fun i ↦ Classical.choose (hlam_ex i)
    have hlam₀_spec : ∀ i : Fin n, b i * b i = lam₀ i • w := fun i ↦
      (Classical.choose_spec (hlam_ex i)).symm
    have hlam₀_ne : ∃ j : Fin n, lam₀ j ≠ 0 := by
      by_contra hall; push Not at hall
      have hsq_bot : squareSubmodule K A = ⊥ := by
        rw [squareSubmodule_eq_span_mul_self b hb, Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [hlam₀_spec i, hall i, zero_smul]
      rw [hsq_bot, finrank_bot] at hdim1
      omega
    let S : Finset (Fin n) := support b w
    have hS_ne : S.Nonempty := support_nonempty_iff.mpr hw_ne
    let k : ℕ := S.card
    have hk : 1 ≤ k := Finset.card_pos.mpr hS_ne
    have hkn : k ≤ n := by simpa [k, n] using S.card_le_univ
    let c : Fin n → K := fun j ↦ if j ∈ S then b.repr w j else 1
    have hc_ne : ∀ j : Fin n, c j ≠ 0 := fun j ↦ by
      dsimp [c]
      by_cases hj : j ∈ S
      · simp [hj, mem_support_iff.mp hj]
      · simp [hj]
    let eS : {j : Fin n // j ∈ S} ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let eSc : {j : Fin n // j ∉ S} ≃ Fin (n - k) := by
      refine Fintype.equivFinOfCardEq ?_
      dsimp [k]
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    let σ : Fin n ≃ Fin n :=
      (finCongr (Nat.add_sub_of_le hkn).symm).trans
        (finSumFinEquiv.symm.trans
          ((eS.symm.sumCongr eSc.symm).trans (Equiv.sumCompl (· ∈ S))))
    have hσ_lt : ∀ r : Fin n, r.val < k ↔ σ r ∈ S := by
      intro r
      dsimp [σ]
      by_cases hr : r.val < k
      · have hsum : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hkn).symm r) =
            Sum.inl ⟨r.val, hr⟩ := by
          apply finSumFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          ext; simp
        rw [hsum]
        simp [hr]
      · have hsum : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hkn).symm r) =
            Sum.inr ⟨r.val - k, by omega⟩ := by
          apply finSumFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          ext; simp; omega
        have hnot : (eSc.symm ⟨r.val - k, by omega⟩).1 ∉ S :=
          (eSc.symm ⟨r.val - k, by omega⟩).2
        rw [hsum]
        simp [hr, hnot]
    let b' : Module.Basis (Fin n) K A :=
      (b.unitsSMul fun j ↦ Units.mk0 (c j) (hc_ne j)).reindex σ.symm
    have hb'_apply : ∀ r : Fin n, b' r = c (σ r) • b (σ r) := fun r ↦ by
      simp [b', Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply]
    have hb'_nat : IsNaturalBasis b' := fun r₁ r₂ hne ↦ by
      rw [hb'_apply, hb'_apply, smul_mul_assoc, mul_smul_comm,
        hb (σ r₁) (σ r₂) (fun h ↦ hne (σ.injective h)), smul_zero, smul_zero]
    have hw_eq_sum : w = ∑ r : Fin n, if r.val < k then b' r else 0 := by
      have hw_supp : w = ∑ j ∈ S, b.repr w j • b j := (sum_support_smul_basis b w).symm
      rw [hw_supp, Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r.val < k
        · have hmemS : σ r ∈ S := (hσ_lt r).mp hr
          simp [hr, hb'_apply, c, hmemS]
        · have hnotS : σ r ∉ S := fun h ↦ hr ((hσ_lt r).mpr h)
          have h0 : b.repr w (σ r) = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hnotS)
          simp [hr, h0]
      · intro j _ hjS
        have h0 : b.repr w j = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hjS)
        simp [h0]
    let lam : Fin n → K := fun r ↦ c (σ r) ^ 2 * lam₀ (σ r)
    have hb'_sq : ∀ r : Fin n,
        b' r * b' r = lam r • ∑ s : Fin n, if s.val < k then b' s else 0 := fun r ↦ by
      rw [← hw_eq_sum, hb'_apply, smul_mul_assoc, mul_smul_comm, hlam₀_spec (σ r),
        smul_smul, smul_smul]
      dsimp [lam]; congr 1; ring
    have hlam_ne : ∃ r : Fin n, lam r ≠ 0 := by
      obtain ⟨j, hj⟩ := hlam₀_ne
      refine ⟨σ.symm j, ?_⟩
      dsimp [lam]
      rw [σ.apply_symm_apply]
      exact mul_ne_zero (pow_ne_zero 2 (hc_ne j)) hj
    have hw_sq_zero : w * w = 0 := by
      have hmem2 : w * w ∈ derivedSeries K A 2 := by
        rw [derivedSeries_succ, derivedSeries_one]
        exact mul_mem_mulSubmodule hw_mem hw_mem
      rwa [hder2, Submodule.mem_bot] at hmem2
    have hsum_zero : ∑ r : Fin n with r.val < k, lam r = 0 := by
      have hw_sq_calc : w * w = (∑ r : Fin n with r.val < k, lam r) • w := by
        conv_lhs => rw [hw_eq_sum]
        rw [Finset.sum_mul]
        have hterm : ∀ r : Fin n,
            (if r.val < k then b' r else 0) * (∑ s : Fin n, if s.val < k then b' s else 0) =
              if r.val < k then lam r • w else 0 := fun r ↦ by
          by_cases hr : r.val < k
          · simp only [hr, ite_true, Finset.mul_sum]
            rw [Finset.sum_eq_single r]
            · simp only [hr, ite_true, hb'_sq r, ← hw_eq_sum]
            · intro s _ hsr
              by_cases hs : s.val < k
              · simp [hs, hb'_nat r s hsr.symm]
              · simp [hs]
            · intro hmem; exact (hmem (Finset.mem_univ r)).elim
          · simp [hr]
        simp_rw [hterm]
        rw [← Finset.sum_filter, ← Finset.sum_smul]
      rw [hw_sq_calc, smul_eq_zero] at hw_sq_zero
      exact hw_sq_zero.resolve_right hw_ne
    have hmat_eq : structureMatrix b' = solvableOneDimDerivedMatrix k hk hkn lam := by
      ext r s
      rw [structureMatrix_apply, hb'_sq r, solvableOneDimDerivedMatrix_apply, map_smul,
        map_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, finsupp_finset_sum_apply]
      by_cases hs : s.val < k
      · simp only [hs, ite_true]
        rw [Finset.sum_eq_single s]
        · simp [hs, b'.repr_self]
        · intro t _ hts
          by_cases ht : t.val < k
          · simp [ht, b'.repr_self, Finsupp.single_eq_of_ne (Ne.symm hts)]
          · simp [ht]
        · intro hmem; exact (hmem (Finset.mem_univ s)).elim
      · simp only [hs, ite_false]
        have hsum0 : (∑ t : Fin n, b'.repr (if t.val < k then b' t else 0) s) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          by_cases ht : t.val < k
          · have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
            simp [ht, b'.repr_self, Finsupp.single_eq_of_ne hts.symm]
          · simp [ht]
        rw [hsum0, mul_zero]
    refine ⟨n, k, hk, hkn, lam, hlam_ne, hsum_zero, ⟨?_⟩⟩
    exact (equivOfMatrix b' hb'_nat).trans
      { toFun := fun x ↦ x
        invFun := fun y ↦ y
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_mul' := fun x y ↦ funext fun j ↦ by
          change ∑ i : Fin n, structureMatrix b' i j * (x i * y i) =
            ∑ i : Fin n, solvableOneDimDerivedMatrix k hk hkn lam i j * (x i * y i)
          rw [hmat_eq] }
  · rintro ⟨n, k, hk, hkn, lam, _, hsum, ⟨e⟩⟩
    have hbot := derivedSeries_two_solvableOneDimDerived_eq_bot k hk hkn lam hsum
    have hmap := derivedSeries_map e 2
    rw [hbot, Submodule.map_eq_bot_iff] at hmap
    exact hmap

end Classification

/-! ### 4. Block lower-triangular family `F(E₁, …, Eᵣ)` (`Definition 2.2`) -/

section BlockFamily

/-- Equivalence decomposing `Fin n` into a prefix `Fin m` and suffix `Fin (n - m)` when `m ≤ n`. -/
@[expose] def blockSplitEquiv {m n : ℕ} (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))

theorem blockSplitEquiv_inl_val {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    (blockSplitEquiv hm (Sum.inl i)).val = i.val := by
  simp [blockSplitEquiv]

theorem blockSplitEquiv_inr_val {m n : ℕ} (hm : m ≤ n) (u : Fin (n - m)) :
    (blockSplitEquiv hm (Sum.inr u)).val = m + u.val := by
  simp [blockSplitEquiv]

theorem blockSplitEquiv_symm_of_lt {m n : ℕ} (hm : m ≤ n) {x : Fin n} (hx : x.val < m) :
    (blockSplitEquiv hm).symm x = Sum.inl ⟨x.val, hx⟩ := by
  apply (blockSplitEquiv hm).injective
  rw [Equiv.apply_symm_apply]
  ext; simp [blockSplitEquiv]

theorem blockSplitEquiv_symm_of_ge {m n : ℕ} (hm : m ≤ n) {x : Fin n} (hx : m ≤ x.val) :
    (blockSplitEquiv hm).symm x = Sum.inr ⟨x.val - m, by omega⟩ := by
  apply (blockSplitEquiv hm).injective
  rw [Equiv.apply_symm_apply]
  ext; simp [blockSplitEquiv]; omega

/-- Block diagonal matrix with diagonal blocks `solvableOneDimDerivedMatrix (k s) ... (lam s)`. -/
@[expose] def solvableBlockDiagMatrix {K : Type*} [Zero K] {r : ℕ} (d k : Fin r → ℕ)
    (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K) :
    Matrix (Fin (∑ s, d s)) (Fin (∑ s, d s)) K :=
  (Matrix.blockDiagonal' fun s ↦
    solvableOneDimDerivedMatrix (k s) (hk1 s) (hkd s) (lam s)).submatrix
    finSigmaFinEquiv.symm finSigmaFinEquiv.symm

theorem solvableBlockDiagMatrix_def {K : Type*} [Zero K] {r : ℕ} (d k : Fin r → ℕ)
    (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K) :
    solvableBlockDiagMatrix d k hk1 hkd lam =
      (Matrix.blockDiagonal' fun s ↦
        solvableOneDimDerivedMatrix (k s) (hk1 s) (hkd s) (lam s)).submatrix
        finSigmaFinEquiv.symm finSigmaFinEquiv.symm := rfl

@[simp] theorem solvableBlockDiagMatrix_apply_sigma {K : Type*} [Zero K] {r : ℕ}
    (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (p q : (s : Fin r) × Fin (d s)) :
    solvableBlockDiagMatrix d k hk1 hkd lam (finSigmaFinEquiv p) (finSigmaFinEquiv q) =
      if p.1 = q.1 then
        if q.2.val < k p.1 then lam p.1 p.2 else 0
      else 0 := by
  rcases p with ⟨s₁, i⟩
  rcases q with ⟨s₂, j⟩
  simp only [solvableBlockDiagMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal'_apply]
  by_cases h : s₁ = s₂
  · subst h; simp
  · simp [h]

/-- Block lower-triangular structure matrix `[[A_diag, 0], [C, L]]` of `Definition 2.2`. -/
@[expose] def solvableBlockLowerMatrix {K : Type*} [Zero K] {r n : ℕ} (d k : Fin r → ℕ)
    (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K) :
    Matrix (Fin n) (Fin n) K :=
  (Matrix.fromBlocks
    (solvableBlockDiagMatrix d k hk1 hkd lam)
    (0 : Matrix (Fin (∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    C L).submatrix (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm

theorem solvableBlockLowerMatrix_def {K : Type*} [Zero K] {r n : ℕ} (d k : Fin r → ℕ)
    (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K) :
    solvableBlockLowerMatrix d k hk1 hkd lam hm C L =
      (Matrix.fromBlocks
        (solvableBlockDiagMatrix d k hk1 hkd lam)
        (0 : Matrix (Fin (∑ s, d s)) (Fin (n - ∑ s, d s)) K)
        C L).submatrix (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm := rfl

@[simp] theorem solvableBlockLowerMatrix_inl_inl {K : Type*} [Zero K] {r n : ℕ}
    (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (i j : Fin (∑ s, d s)) :
    solvableBlockLowerMatrix d k hk1 hkd lam hm C L
      (blockSplitEquiv hm (Sum.inl i)) (blockSplitEquiv hm (Sum.inl j)) =
      solvableBlockDiagMatrix d k hk1 hkd lam i j := by
  simp [solvableBlockLowerMatrix]

@[simp] theorem solvableBlockLowerMatrix_inl_inr {K : Type*} [Zero K] {r n : ℕ}
    (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (i : Fin (∑ s, d s)) (v : Fin (n - ∑ s, d s)) :
    solvableBlockLowerMatrix d k hk1 hkd lam hm C L
      (blockSplitEquiv hm (Sum.inl i)) (blockSplitEquiv hm (Sum.inr v)) = 0 := by
  simp [solvableBlockLowerMatrix]

@[simp] theorem solvableBlockLowerMatrix_inr_inl {K : Type*} [Zero K] {r n : ℕ}
    (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (u : Fin (n - ∑ s, d s)) (j : Fin (∑ s, d s)) :
    solvableBlockLowerMatrix d k hk1 hkd lam hm C L
      (blockSplitEquiv hm (Sum.inr u)) (blockSplitEquiv hm (Sum.inl j)) = C u j := by
  simp [solvableBlockLowerMatrix]

@[simp] theorem solvableBlockLowerMatrix_inr_inr {K : Type*} [Zero K] {r n : ℕ}
    (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (u v : Fin (n - ∑ s, d s)) :
    solvableBlockLowerMatrix d k hk1 hkd lam hm C L
      (blockSplitEquiv hm (Sum.inr u)) (blockSplitEquiv hm (Sum.inr v)) = L u v := by
  simp [solvableBlockLowerMatrix]

/-- `Definition 2.2`: an evolution algebra `A` over `K` belongs to the
block lower-triangular family `F(E₁, …, Eᵣ)` (`r ≥ 1`) if it admits a natural basis of size
`n ≥ ∑ s, d s` whose structure matrix has block lower-triangular form `[[A_diag, 0], [C, L]]`
with `A_diag = diag(E₁, …, Eᵣ)` and `L` strictly lower triangular. -/
@[expose] def InSolvableBlockFamily (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {r : ℕ} (_hr : 1 ≤ r) (d k : Fin r → ℕ)
    (_hd : ∀ s, 1 ≤ d s) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K)
    (_hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0) :
    Prop :=
  ∃ (n : ℕ) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K),
    IsNaturalBasis b ∧
    (∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0) ∧
    structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L

theorem inSolvableBlockFamily_def (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {r : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ)
    (hd : ∀ s, 1 ≤ d s) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K)
    (hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0) :
    InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam =
      ∃ (n : ℕ) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
        (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
        (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K),
        IsNaturalBasis b ∧
        (∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0) ∧
        structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L := rfl

theorem inSolvableBlockFamily_iff (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {r : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ)
    (hd : ∀ s, 1 ≤ d s) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K)
    (hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0) :
    InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam ↔
      ∃ (n : ℕ) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
        (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
        (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K),
        IsNaturalBasis b ∧
        (∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0) ∧
        structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L := Iff.rfl

private theorem isNilpotent_implies_isSolvable {R B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring B] [Module R B] (hnil : IsNilpotent R B) : IsSolvable R B := by
  have hle : ∀ q : ℕ, derivedSeries R B q ≤ lowerPower R B (2 ^ q) := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [derivedSeries_succ, show 2 ^ (q + 1) = 2 ^ q + 2 ^ q by ring,
        lowerPower_eq_iSup R B (by have := Nat.one_le_pow (q + 1) 2 (by omega); omega)]
      have hmem : 2 ^ q ∈ Finset.Ico 1 (2 ^ q + 2 ^ q) := by
        simp only [Finset.mem_Ico]
        have := Nat.one_le_pow q 2 (by omega); omega
      refine le_trans (mulSubmodule_mono ih ih) ?_
      have hsub := le_iSup₂ (f := fun j _ ↦
        mulSubmodule R (lowerPower R B j) (lowerPower R B (2 ^ q + 2 ^ q - j))) (2 ^ q) hmem
      rwa [Nat.add_sub_cancel_left] at hsub
  obtain ⟨k, _, hbot⟩ := hnil
  have hk_le : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
  refine ⟨k, le_bot_iff.mp (hbot ▸ le_trans (hle k) (lowerPower_antitone R B (by omega) hk_le))⟩

private theorem isSolvable_of_ideal_and_quotient {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I)
    (hsub : IsSolvable K (idealSubalgebra hI))
    (hquo : IsSolvable K (IdealQuotient hI)) :
    IsSolvable K A := by
  let π := idealQuotientMk hI
  let f : A →ₗ[K] IdealQuotient hI := π
  have hmap_le : ∀ p : ℕ, (derivedSeries K A p).map f ≤ derivedSeries K (IdealQuotient hI) p := by
    intro p; induction p with
    | zero => simp
    | succ p ih =>
      rw [derivedSeries_succ, derivedSeries_succ, Submodule.map_le_iff_le_comap,
        mulSubmodule_le_iff]
      intro x hx y hy
      rw [Submodule.mem_comap]
      change π (x * y) ∈ mulSubmodule K (derivedSeries K (IdealQuotient hI) p)
        (derivedSeries K (IdealQuotient hI) p)
      rw [map_mul]
      exact mul_mem_mulSubmodule (ih (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
        (ih (Submodule.mem_map.mpr ⟨y, hy, rfl⟩))
  obtain ⟨p, hp⟩ := hquo
  have hleI : derivedSeries K A p ≤ I := by
    intro x hx
    have h0 : π x = 0 := by
      have hm := hmap_le p (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      rwa [hp, Submodule.mem_bot] at hm
    exact (idealQuotientMk_eq_zero_iff hI x).mp h0
  let emb : idealSubalgebra hI →ₗ[K] A := (idealSubalgebra hI).toSubmodule.subtype
  have hsub_le : ∀ q : ℕ,
      derivedSeries K A (p + q) ≤ (derivedSeries K (idealSubalgebra hI) q).map emb := by
    intro q; induction q with
    | zero =>
      rw [add_zero, derivedSeries_zero, Submodule.map_top, Submodule.range_subtype,
        toSubmodule_idealSubalgebra]
      exact hleI
    | succ q ih =>
      rw [← add_assoc, derivedSeries_succ, derivedSeries_succ, mulSubmodule_le_iff]
      intro x hx y hy
      rcases Submodule.mem_map.mp (ih hx) with ⟨x', hx', rfl⟩
      rcases Submodule.mem_map.mp (ih hy) with ⟨y', hy', rfl⟩
      exact Submodule.mem_map.mpr ⟨x' * y', mul_mem_mulSubmodule hx' hy', rfl⟩
  obtain ⟨q, hq⟩ := hsub
  refine ⟨p + q, le_bot_iff.mp ?_⟩
  have h := hsub_le q
  rwa [hq, Submodule.map_bot] at h

/-- Block lower-triangular decomposition: in `F(E₁, …, Eᵣ)`, relative to a
witnessing block-lower-triangular basis `b`, the span `I` of the first `m = ∑ s, d s` basis vectors
(corresponding to `⊕_{s=1}^r E_s`) is a basic ideal of dimension `m`, the quotient is a nilpotent
evolution algebra, and `A` itself is solvable. -/
theorem InSolvableBlockFamily.exists_basicIdeal_quotient_nilpotent_and_isSolvable
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam) :
    IsSolvable K A ∧
      ∃ (n : ℕ) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
        (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
        (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K),
        IsNaturalBasis b ∧
        (∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0) ∧
        structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L ∧
        let I : Submodule K A := Submodule.span K (b '' {i : Fin n | i.val < ∑ s, d s})
        IsBasicIdeal b I ∧
        Module.finrank K I = ∑ s, d s ∧
        ∀ hI : IsTwoSidedIdealSubmodule K I,
          IsEvolutionAlgebra K (IdealQuotient hI) ∧ IsNilpotent K (IdealQuotient hI) := by
  obtain ⟨n, hm, b, C, L, hb, hL_tri, hmat⟩ := hF
  let m := ∑ s : Fin r, d s
  let S : Set (Fin n) := {i : Fin n | i.val < m}
  have hclosed : ∀ i ∈ S, b i * b i ∈ Submodule.span K (b '' S) := by
    intro i hi
    rw [mul_self_eq_sum_structureMatrix b i]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.val < m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have hi_eq : i = blockSplitEquiv hm (Sum.inl ⟨i.val, hi⟩) := by
        rw [← blockSplitEquiv_symm_of_lt hm hi, Equiv.apply_symm_apply]
      have hj_eq : j = blockSplitEquiv hm (Sum.inr ⟨j.val - m, by omega⟩) := by
        rw [← blockSplitEquiv_symm_of_ge hm (by omega), Equiv.apply_symm_apply]
      have h0 : structureMatrix b i j = 0 := by
        rw [hmat, hi_eq, hj_eq, solvableBlockLowerMatrix_inl_inr]
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  have hbasic : IsBasicIdeal b (Submodule.span K (b '' S)) :=
    isBasicIdeal_span_image_of_closed b hb hclosed
  have hfin_I : Module.finrank K (Submodule.span K (b '' S)) = m := by
    let fS : Fin m → A := fun j ↦ b ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hfS_li : LinearIndependent K fS :=
      b.linearIndependent.comp (fun j : Fin m ↦ (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin n))
        (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hfS_rng : Set.range fS = b '' S := by
      ext x; simp only [Set.mem_range, Set.mem_image, fS, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩, j.isLt, hj⟩,
        fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.val, hi⟩, hx⟩⟩
    rw [← hfS_rng, finrank_span_eq_card hfS_li, Fintype.card_fin]
  have hI : IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S)) := hbasic.1
  have hquo_props : ∀ hI' : IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S)),
      IsEvolutionAlgebra K (IdealQuotient hI') ∧ IsNilpotent K (IdealQuotient hI') := by
    intro hI'
    refine ⟨isEvolutionAlgebra_idealQuotient (IsEvolutionAlgebra.of_basis b hb) hI', ?_⟩
    let q := quotientNaturalBasis b hI'
    have hq_nat : IsNaturalBasis q := isNaturalBasis_quotientNaturalBasis b hb hI'
    rw [isNilpotent_iff_exists_strictlyUpperTriangular q hq_nat]
    have hcard : Fintype.card {i : Fin n // i ∉ S} = n - m := by
      have hc : Fintype.card {i : Fin n // i ∈ S} = m := by
        refine (Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1.val, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, by omega⟩, y.2⟩
            left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
            right_inv := fun _ ↦ Fin.ext rfl }).trans (Fintype.card_fin m)
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hc]
    let e : {i : Fin n // i ∉ S} ≃ Fin (n - m) :=
      { toFun := fun u ↦ ⟨n - 1 - u.1.val, by
          have hu : m ≤ u.1.val := not_lt.mp u.2
          have hun : u.1.val < n := u.1.isLt
          omega⟩
        invFun := fun v ↦ ⟨⟨n - 1 - v.val, by omega⟩, by
          change ¬ (n - 1 - v.val < m); omega⟩
        left_inv := fun u ↦ by
          have hu : m ≤ u.1.val := not_lt.mp u.2
          have hun : u.1.val < n := u.1.isLt
          ext; dsimp; omega
        right_inv := fun v ↦ by
          ext; dsimp; omega }
    refine ⟨e.trans (finCongr hcard.symm), fun u v huv ↦ ?_⟩
    have hu : m ≤ u.1.val := not_lt.mp u.2
    have hv : m ≤ v.1.val := not_lt.mp v.2
    have hmul_ne : b u.1 * b u.1 ∉ Submodule.span K (b '' S) := by
      intro hmem
      have hq0 : q u * q u = 0 := by
        rw [quotientNaturalBasis_apply, ← map_mul]
        exact (idealQuotientMk_eq_zero_iff hI' _).mpr hmem
      apply huv
      rw [structureMatrix_apply, hq0, map_zero, Finsupp.zero_apply]
    have hv_in : structureMatrix b u.1 v.1 ≠ 0 := by
      intro h0
      apply huv
      rw [structureMatrix_apply, quotientNaturalBasis_apply, ← map_mul,
        mul_self_eq_sum_structureMatrix b u.1, map_sum, map_sum, finsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjS : j ∈ S
      · have hj0 : idealQuotientMk hI' (b j) = 0 :=
          (idealQuotientMk_eq_zero_iff hI' _).mpr (Submodule.subset_span ⟨j, hjS, rfl⟩)
        simp [hj0]
      · rw [map_smul, ← quotientNaturalBasis_apply b hI' ⟨j, hjS⟩, map_smul, q.repr_self,
          Finsupp.smul_apply, smul_eq_mul]
        by_cases hjv : (⟨j, hjS⟩ : {i : Fin n // i ∉ S}) = v
        · subst hjv; simp only [Finsupp.single_eq_same, mul_one]; exact h0
        · simp [Finsupp.single_eq_of_ne (Ne.symm hjv)]
    have hu_eq : u.1 = blockSplitEquiv hm (Sum.inr ⟨u.1.val - m, by omega⟩) := by
      dsimp [m]; rw [← blockSplitEquiv_symm_of_ge hm hu, Equiv.apply_symm_apply]
    have hv_eq : v.1 = blockSplitEquiv hm (Sum.inr ⟨v.1.val - m, by omega⟩) := by
      dsimp [m]; rw [← blockSplitEquiv_symm_of_ge hm hv, Equiv.apply_symm_apply]
    rw [hmat, hu_eq, hv_eq, solvableBlockLowerMatrix_inr_inr] at hv_in
    have hlt_uv : (⟨v.1.val - m, by omega⟩ : Fin (n - m)) < ⟨u.1.val - m, by omega⟩ := by
      by_contra hle; exact hv_in (hL_tri _ _ (not_lt.mp hle))
    have hlt_val : v.1.val < u.1.val := by
      have := Fin.lt_def.mp hlt_uv; dsimp at this; omega
    exact Fin.lt_def.mpr (by dsimp [e]; omega)
  have hsub_solv : IsSolvable K (idealSubalgebra hI) := by
    let idxOf : (s : Fin r) × Fin (d s) → Fin n := fun p ↦
      blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv p))
    let w : Fin r → A := fun s ↦
      ∑ j : Fin (d s), if j.val < k s then b (idxOf ⟨s, j⟩) else 0
    have hw_mem : ∀ s : Fin r, w s ∈ idealSubalgebra hI := fun s ↦ by
      rw [mem_idealSubalgebra_iff]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : j.val < k s
      · simp only [hj, ite_true]
        refine Submodule.subset_span ⟨idxOf ⟨s, j⟩, ?_, rfl⟩
        change (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))).val < m
        rw [blockSplitEquiv_inl_val]
        exact (finSigmaFinEquiv ⟨s, j⟩).isLt
      · simp [hj]
    have hw_disj : ∀ s₁ s₂ : Fin r, s₁ ≠ s₂ → w s₁ * w s₂ = 0 := fun s₁ s₂ hne ↦ by
      refine hb.mul_eq_zero_of_disjoint_support (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
      have h1 : ∃ j₁ : Fin (d s₁), j₁.val < k s₁ ∧ idxOf ⟨s₁, j₁⟩ = x := by
        by_contra hall; push Not at hall
        have hrepr : b.repr (w s₁) x = 0 := by
          dsimp [w]; rw [map_sum, finsupp_finset_sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : j.val < k s₁
          · simp [hj, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hall j hj))]
          · simp [hj]
        exact mem_support_iff.mp hx₁ hrepr
      have h2 : ∃ j₂ : Fin (d s₂), j₂.val < k s₂ ∧ idxOf ⟨s₂, j₂⟩ = x := by
        by_contra hall; push Not at hall
        have hrepr : b.repr (w s₂) x = 0 := by
          dsimp [w]; rw [map_sum, finsupp_finset_sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : j.val < k s₂
          · simp [hj, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hall j hj))]
          · simp [hj]
        exact mem_support_iff.mp hx₂ hrepr
      obtain ⟨j₁, _, hx1⟩ := h1
      obtain ⟨j₂, _, hx2⟩ := h2
      have hinj := finSigmaFinEquiv.injective
        (Sum.inl.inj ((blockSplitEquiv hm).injective (hx1.trans hx2.symm)))
      exact hne (congrArg Sigma.fst hinj)
    have hb_idx_sq : ∀ (s : Fin r) (j : Fin (d s)),
        b (idxOf ⟨s, j⟩) * b (idxOf ⟨s, j⟩) = lam s j • w s := fun s j ↦ by
      rw [mul_self_eq_sum_structureMatrix b (idxOf ⟨s, j⟩)]
      dsimp [w]; rw [Finset.smul_sum, ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type]
      have hright : (∑ v : Fin (n - m),
          b.repr (b (idxOf ⟨s, j⟩) * b (idxOf ⟨s, j⟩)) (blockSplitEquiv hm (Sum.inr v)) •
            b (blockSplitEquiv hm (Sum.inr v))) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have h0 : b.repr (b (idxOf ⟨s, j⟩) * b (idxOf ⟨s, j⟩))
            (blockSplitEquiv hm (Sum.inr v)) = 0 := by
          rw [← structureMatrix_apply b ((blockSplitEquiv hm) (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))]
          rw [hmat, solvableBlockLowerMatrix_inl_inr]
        simp [h0]
      rw [hright, add_zero, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hentry : b.repr (b (idxOf ⟨s, j⟩) * b (idxOf ⟨s, j⟩))
            (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s, l⟩))) =
            if l.val < k s then lam s j else 0 := by
          rw [← structureMatrix_apply b ((blockSplitEquiv hm) (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))]
          rw [hmat, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
          simp
        rw [hentry]
        by_cases hl : l.val < k s <;> simp [hl, idxOf]
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hentry : b.repr (b (idxOf ⟨s, j⟩) * b (idxOf ⟨s, j⟩))
            (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s', l⟩))) = 0 := by
          rw [← structureMatrix_apply b ((blockSplitEquiv hm) (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))]
          rw [hmat, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
          simp [Ne.symm hs']
        simp [hentry]
      · intro hmem; exact (hmem (Finset.mem_univ s)).elim
    have hw_sq_zero : ∀ s : Fin r, w s * w s = 0 := fun s ↦ by
      dsimp [w]
      rw [Finset.sum_mul]
      have hterm : ∀ j : Fin (d s),
          (if j.val < k s then b (idxOf ⟨s, j⟩) else 0) *
            (∑ l : Fin (d s), if l.val < k s then b (idxOf ⟨s, l⟩) else 0) =
            if j.val < k s then lam s j • w s else 0 := fun j ↦ by
        by_cases hj : j.val < k s
        · simp only [hj, ite_true, Finset.mul_sum]
          rw [Finset.sum_eq_single j]
          · simp [hj, hb_idx_sq s j]
          · intro l _ hlj
            by_cases hl : l.val < k s
            · have hne : idxOf ⟨s, j⟩ ≠ idxOf ⟨s, l⟩ := fun h ↦ by
                have hinj := finSigmaFinEquiv.injective
                  (Sum.inl.inj ((blockSplitEquiv hm).injective h))
                exact hlj.symm (eq_of_heq (Sigma.mk.inj hinj).2)
              simp [hl, hb _ _ hne]
            · simp [hl]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
        · simp [hj]
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Finset.sum_smul, (hlam s).2, zero_smul]
    let W : Submodule K A := Submodule.span K (Set.range w)
    have hsq_le_W : ∀ x ∈ squareSubmodule K (idealSubalgebra hI), (x : A) ∈ W := by
      intro x hx
      rw [squareSubmodule_def, mulSubmodule_def] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨u', _, v', _, rfl⟩
        have huI : (u' : A) ∈ Submodule.span K (b '' S) :=
          (mem_idealSubalgebra_iff hI).mp u'.2
        have hvI : (v' : A) ∈ Submodule.span K (b '' S) :=
          (mem_idealSubalgebra_iff hI).mp v'.2
        refine Submodule.span_induction (p := fun a _ ↦ a * (v' : A) ∈ W)
          (?_) (by simp) (fun a₁ a₂ _ _ h1 h2 ↦ by rw [add_mul]; exact W.add_mem h1 h2)
          (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact W.smul_mem c ha) huI
        rintro _ ⟨i, hiS, rfl⟩
        refine Submodule.span_induction (p := fun d' _ ↦ b i * d' ∈ W)
          (?_) (by simp) (fun d₁ d₂ _ _ h1 h2 ↦ by rw [mul_add]; exact W.add_mem h1 h2)
          (fun c d' _ hd' ↦ by rw [mul_smul_comm]; exact W.smul_mem c hd') hvI
        rintro _ ⟨j, _, rfl⟩
        by_cases hij : i = j
        · subst hij
          let p := finSigmaFinEquiv.symm ⟨i.val, hiS⟩
          have hi_eq : i = idxOf p := by
            dsimp [idxOf, p]
            rw [Equiv.apply_symm_apply, ← blockSplitEquiv_symm_of_lt hm hiS, Equiv.apply_symm_apply]
          rw [hi_eq, hb_idx_sq]
          exact W.smul_mem _ (Submodule.subset_span ⟨p.1, rfl⟩)
        · rw [hb i j hij]; exact W.zero_mem
      | zero => exact Submodule.zero_mem W
      | add _ _ _ _ ha hb' => exact W.add_mem ha hb'
      | smul c _ _ ha => exact W.smul_mem c ha
    refine ⟨2, le_bot_iff.mp ?_⟩
    rw [derivedSeries_succ, derivedSeries_one, mulSubmodule_le_iff]
    intro x hx y hy
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change (x : A) * (y : A) = 0
    have hxW := hsq_le_W x hx
    have hyW := hsq_le_W y hy
    refine Submodule.span_induction (p := fun a _ ↦ a * (y : A) = 0)
      (?_) (by simp) (fun a₁ a₂ _ _ h1 h2 ↦ by rw [add_mul, h1, h2, add_zero])
      (fun c a _ ha ↦ by rw [smul_mul_assoc, ha, smul_zero]) hxW
    rintro _ ⟨s₁, rfl⟩
    refine Submodule.span_induction (p := fun d' _ ↦ w s₁ * d' = 0)
      (?_) (by simp) (fun d₁ d₂ _ _ h1 h2 ↦ by rw [mul_add, h1, h2, add_zero])
      (fun c d' _ hd' ↦ by rw [mul_smul_comm, hd', smul_zero]) hyW
    rintro _ ⟨s₂, rfl⟩
    by_cases hs : s₁ = s₂
    · subst hs; exact hw_sq_zero s₁
    · exact hw_disj s₁ s₂ hs
  exact ⟨isSolvable_of_ideal_and_quotient hI hsub_solv
      (isNilpotent_implies_isSolvable (hquo_props hI).2),
    n, hm, b, C, L, hb, hL_tri, hmat, hbasic, hfin_I, hquo_props⟩

/-- Every algebra in `F(E₁, …, Eᵣ)` is solvable (`Definition 2.2`). -/
theorem InSolvableBlockFamily.isSolvable
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam) :
    IsSolvable K A :=
  hF.exists_basicIdeal_quotient_nilpotent_and_isSolvable.1

end BlockFamily

end Papers.arxiv_2502_05619
end
