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

public import Papers.arxiv_2502_05619.SolvableDerivedCorollaries
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block-Lower-Triangular Normal Form and Quotient Shifting Helpers (`Theorem 6.10`)

Normal-form definitions (`IsBlockLowerTriangularWithBlocks`, `IsSupersolvableMaxIndexMatrix`),
derived-ideal quotient criteria, and `1 × 1` / `2 × 2` leading-block quotient shift infrastructure
for **Theorem 6.10** and **Corollary 6.11** of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Block-lower-triangular normal form and rank / quotient helpers -/

section NormalFormDefs

/-- `IsBlockLowerTriangularWithBlocks M starts` holds when `M : Matrix (Fin n) (Fin n) K` is
block lower triangular with `2 × 2` diagonal blocks `[[1, 1], [-1, -1]]` at `(s, s + 1)` for
`s ∈ starts` and `1 × 1` zero blocks `(0)` at all remaining diagonal indices. -/
@[expose] def IsBlockLowerTriangularWithBlocks {n : ℕ} {K : Type*} [Zero K] [One K] [Neg K]
    (M : Matrix (Fin n) (Fin n) K) (starts : Finset ℕ) : Prop :=
  (∀ s ∈ starts, s + 1 < n ∧ s + 1 ∉ starts) ∧
  (∀ i j : Fin n, i.val < j.val →
    (∃ s ∈ starts, i.val = s ∧ j.val = s + 1) ∨ M i j = 0) ∧
  (∀ s : Fin n, s.val ∈ starts →
    ∃ h : s.val + 1 < n,
      M s s = 1 ∧ M s ⟨s.val + 1, h⟩ = 1 ∧
      M ⟨s.val + 1, h⟩ s = -1 ∧ M ⟨s.val + 1, h⟩ ⟨s.val + 1, h⟩ = -1) ∧
  (∀ i : Fin n, i.val ∉ starts → ¬ (0 < i.val ∧ i.val - 1 ∈ starts) → M i i = 0)

theorem isBlockLowerTriangularWithBlocks_iff {n : ℕ} {K : Type*} [Zero K] [One K] [Neg K]
    (M : Matrix (Fin n) (Fin n) K) (starts : Finset ℕ) :
    IsBlockLowerTriangularWithBlocks M starts ↔
      (∀ s ∈ starts, s + 1 < n ∧ s + 1 ∉ starts) ∧
      (∀ i j : Fin n, i.val < j.val →
        (∃ s ∈ starts, i.val = s ∧ j.val = s + 1) ∨ M i j = 0) ∧
      (∀ s : Fin n, s.val ∈ starts →
        ∃ h : s.val + 1 < n,
          M s s = 1 ∧ M s ⟨s.val + 1, h⟩ = 1 ∧
          M ⟨s.val + 1, h⟩ s = -1 ∧ M ⟨s.val + 1, h⟩ ⟨s.val + 1, h⟩ = -1) ∧
      (∀ i : Fin n, i.val ∉ starts → ¬ (0 < i.val ∧ i.val - 1 ∈ starts) → M i i = 0) :=
  Iff.rfl

/-- Normal-form matrix condition **(ii) of Theorem 6.10**:
`M` has rank `n - 1` and is block lower triangular with `1 × 1` zero blocks and `2 × 2` blocks
`[[1, 1], [-1, -1]]` along its diagonal. -/
@[expose] def IsSupersolvableMaxIndexMatrix {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) : Prop :=
  M.rank = n - 1 ∧ ∃ starts : Finset ℕ, IsBlockLowerTriangularWithBlocks M starts

theorem isSupersolvableMaxIndexMatrix_iff {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) :
    IsSupersolvableMaxIndexMatrix M ↔
      M.rank = n - 1 ∧ ∃ starts : Finset ℕ, IsBlockLowerTriangularWithBlocks M starts :=
  Iff.rfl

theorem rank_structureMatrix_eq_finrank_squareSubmodule {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Fintype ι] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    (structureMatrix b).rank = Module.finrank K (squareSubmodule K A) := by
  classical
  rw [Matrix.rank_eq_finrank_span_row, squareSubmodule_eq_span_mul_self b hb]
  let e : A ≃ₗ[K] (ι → K) := b.equivFun
  have hmap :
      (Submodule.span K (Set.range fun i : ι ↦ b i * b i)).map e.toLinearMap =
        Submodule.span K (Set.range (structureMatrix b).row) := by
    rw [Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_range, e]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, funext fun j ↦ ?_⟩
      simp [Matrix.row_apply, structureMatrix_apply]
    · rintro ⟨i, rfl⟩
      refine ⟨b i * b i, ⟨i, rfl⟩, funext fun j ↦ ?_⟩
      simp [Matrix.row_apply, structureMatrix_apply]
  rw [← hmap, LinearEquiv.finrank_map_eq]

theorem isSolvable_idealQuotient_of_isSolvable {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    (hsolv : IsSolvable K A) {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    IsSolvable K (IdealQuotient hI) := by
  rcases hsolv with ⟨m, hm⟩
  refine ⟨m, le_bot_iff.mp fun q hq ↦ ?_⟩
  rw [derivedSeries_idealQuotient_eq_map hI m] at hq
  rcases Submodule.mem_map.mp hq with ⟨x, hx, rfl⟩
  have hx0 : x = 0 := (Submodule.mem_bot K).mp (hm ▸ hx)
  rw [hx0, map_zero, Submodule.mem_bot]

theorem isSolvableOfIndex_idealQuotient_eq_iff {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {I J : Submodule K A} (heq : I = J)
    (hI : IsTwoSidedIdealSubmodule K I) (hJ : IsTwoSidedIdealSubmodule K J) {m : ℕ} :
    IsSolvableOfIndex K (IdealQuotient hI) m ↔ IsSolvableOfIndex K (IdealQuotient hJ) m := by
  subst heq; rfl

theorem eq_derivedSeries_of_finrank_ideal {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    [FiniteDimensional K A] (hmax : HasMaxSolvabilityIndex K A)
    {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank K A)
    (hdimI : Module.finrank K ↥I = k) :
    derivedSeries K A (Module.finrank K A - k) = I := by
  let n := Module.finrank K A
  let Q := IdealQuotient hI
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (idealQuotientMk hI : A →ₗ[K] Q)
      (idealQuotientMk_surjective hI)
  have hQ_dim : Module.finrank K Q = n - k := by
    have htot := Submodule.finrank_quotient_add_finrank I
    change Module.finrank K Q + Module.finrank K ↥I = n at htot
    omega
  have hQ_solv : IsSolvable K Q := isSolvable_idealQuotient_of_isSolvable hmax.isSolvable hI
  have hQ_der : derivedSeries K Q (n - k) = ⊥ := by
    by_cases hn_eq : n = k
    · have : Subsingleton Q := (Module.finrank_zero_iff (R := K)).mp (by omega)
      rw [show n - k = 0 by omega, derivedSeries_zero]
      exact Subsingleton.elim _ _
    · obtain ⟨m₀, hm₀⟩ := hQ_solv
      let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ derivedSeries K Q (m - 1) = ⊥
      have hexP : ∃ m : ℕ, P m := ⟨m₀ + 1, by omega, by simpa using hm₀⟩
      let idx := Nat.find hexP
      have hidx_spec := Nat.find_spec hexP
      have hidx_solv : IsSolvableOfIndex K Q idx :=
        ⟨hidx_spec.1, hidx_spec.2, fun h2 hbot2 ↦ Nat.find_min hexP (m := idx - 1) (by omega)
          ⟨by omega, by rwa [show idx - 1 - 1 = idx - 2 by omega]⟩⟩
      have hle : idx ≤ (n - k) + 1 := by
        simpa [hQ_dim] using solvabilityIndex_le_finrank_add_one hidx_solv
      exact le_bot_iff.mp (hidx_spec.2 ▸ derivedSeries_antitone_crit (by omega : idx - 1 ≤ n - k))
  have hle_I : derivedSeries K A (n - k) ≤ I := by
    intro x hx
    have hmap : idealQuotientMk hI x ∈ derivedSeries K Q (n - k) := by
      rw [derivedSeries_idealQuotient_eq_map hI (n - k)]
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hQ_der, Submodule.mem_bot] at hmap
    exact (idealQuotientMk_eq_zero_iff hI x).mp hmap
  have hdim_der : Module.finrank K ↥(derivedSeries K A (n - k)) = k := by
    have h := hmax.finrank_derivedSeries (k := n - k) (by omega)
    change Module.finrank K ↥(derivedSeries K A (n - k)) + (n - k) = n at h
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle_I (by rw [hdim_der, hdimI])

theorem isSupersolvable_of_algEquiv {K A B : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (hA : IsSupersolvable K A) : IsSupersolvable K B := by
  rcases hA with ⟨n, I, h0, htop, hstep, hideal⟩
  let f : A →ₗ[K] B := (toLinearEquiv e).toLinearMap
  refine ⟨n, fun k ↦ (I k).map f, by simp [h0], ?_, fun k ↦ ?_,
    fun k ↦ isTwoSidedIdealSubmodule_map_equiv e (hideal k)⟩
  · dsimp only; rw [htop, Submodule.map_top]; exact LinearEquiv.range (toLinearEquiv e)
  · have hdim0 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective f (toLinearEquiv e).injective (I k.castSucc))
    have hdim1 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective f (toLinearEquiv e).injective (I k.succ))
    have hdim : Module.finrank K ↥((I k.succ).map f) =
        Module.finrank K ↥((I k.castSucc).map f) + 1 := by
      rw [← hdim0, ← hdim1]; exact (hstep k).2
    refine ⟨lt_of_le_of_ne (Submodule.map_mono (hstep k).1.le) fun heq ↦ ?_, hdim⟩
    have := congrArg (fun S : Submodule K B ↦ Module.finrank K ↥S) heq
    dsimp only at this; omega

/-- Third isomorphism algebra equivalence `(A / J) / (I / J) ≃ₙₐ[K] A / I`. -/
noncomputable def thirdIsoQuotientEquiv {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {J I : Submodule K A} (hJ : IsTwoSidedIdealSubmodule K J)
    (hI : IsTwoSidedIdealSubmodule K I) (hJI : J ≤ I)
    (hImap : IsTwoSidedIdealSubmodule K
      (I.map (idealQuotientMk hJ : A →ₗ[K] IdealQuotient hJ))) :
    IdealQuotient hImap ≃ₙₐ[K] IdealQuotient hI where
  toFun := Quotient.lift
    (Quotient.lift (idealQuotientMk hI) fun x y hxy ↦ by
      have hsub : x - y ∈ J := (Submodule.Quotient.eq (p := J)).mp (Quotient.sound hxy)
      exact (idealQuotientMk_eq_iff hI x y).mpr (hJI hsub))
    fun q₁ q₂ hq ↦ by
      obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ q₁
      obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hJ q₂
      have hsub : idealQuotientMk hJ x - idealQuotientMk hJ y ∈
          I.map (idealQuotientMk hJ : A →ₗ[K] IdealQuotient hJ) :=
        (Submodule.Quotient.eq
          (p := I.map (idealQuotientMk hJ : A →ₗ[K] IdealQuotient hJ))).mp (Quotient.sound hq)
      rcases Submodule.mem_map.mp hsub with ⟨z, hzI, hzx⟩
      have hxz : x - y - z ∈ J := by
        rw [← idealQuotientMk_eq_zero_iff hJ, map_sub, map_sub]
        have hzx' : idealQuotientMk hJ z = idealQuotientMk hJ x - idealQuotientMk hJ y := hzx
        rw [hzx']; abel
      have hxy_I : x - y ∈ I := by
        have heq : x - y = (x - y - z) + z := by abel
        rw [heq]; exact I.add_mem (hJI hxz) hzI
      exact (idealQuotientMk_eq_iff hI x y).mpr hxy_I
  invFun := Quotient.lift
    (fun x : A ↦ idealQuotientMk hImap (idealQuotientMk hJ x))
    fun x y hxy ↦ by
      have hsub : x - y ∈ I := (Submodule.Quotient.eq (p := I)).mp (Quotient.sound hxy)
      refine (idealQuotientMk_eq_iff hImap _ _).mpr ?_
      rw [← map_sub (idealQuotientMk hJ)]
      exact Submodule.mem_map.mpr ⟨x - y, hsub, rfl⟩
  left_inv q := by
    obtain ⟨q₀, rfl⟩ := idealQuotientMk_surjective hImap q
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ q₀
    rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI q
    rfl
  map_mul' q₁ q₂ := by
    obtain ⟨r₁, rfl⟩ := idealQuotientMk_surjective hImap q₁
    obtain ⟨r₂, rfl⟩ := idealQuotientMk_surjective hImap q₂
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ r₁
    obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hJ r₂
    rfl
  map_add' q₁ q₂ := by
    obtain ⟨r₁, rfl⟩ := idealQuotientMk_surjective hImap q₁
    obtain ⟨r₂, rfl⟩ := idealQuotientMk_surjective hImap q₂
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ r₁
    obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hJ r₂
    rfl
  map_smul' c q := by
    obtain ⟨r, rfl⟩ := idealQuotientMk_surjective hImap q
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ r
    rfl

theorem isBasicIdeal_reindex_iff {K A ι ι' : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    (b : Module.Basis ι K A) (e : ι ≃ ι') (I : Submodule K A) :
    IsBasicIdeal (b.reindex e) I ↔ IsBasicIdeal b I := by
  simp only [isBasicIdeal_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, by
      rw [hT]; congr 1; ext x; simp only [Set.mem_image, Module.Basis.reindex_apply]
      exact ⟨fun ⟨i', hi', hx⟩ ↦ ⟨e.symm i', ⟨i', hi', rfl⟩, hx⟩,
        fun ⟨i, ⟨i', hi', hi⟩, hx⟩ ↦ ⟨i', hi', hi ▸ hx⟩⟩⟩,
     fun ⟨S, hS⟩ ↦ ⟨e '' S, by
      rw [hS]; congr 1; ext x; simp only [Set.mem_image, Module.Basis.reindex_apply]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨e i, ⟨i, hi, rfl⟩, by simpa using hx⟩,
        fun ⟨i', ⟨i, hi, hi'⟩, hx⟩ ↦ ⟨i, hi, by simpa [← hi'] using hx⟩⟩⟩⟩

end NormalFormDefs

/-! ### 2. Quotient shift and basis-prepending lemmas for `1 × 1` and `2 × 2` leading blocks -/

section QuotientShift

/-- Index equivalence dropping the first basis coordinate `{0}` from `Fin n` (`1 ≤ n`). -/
def tailOneEquiv {n : ℕ} (hn : 1 ≤ n) :
    {i : Fin n // i ∉ ({⟨0, hn⟩} : Set (Fin n))} ≃ Fin (n - 1) where
  toFun i := ⟨i.1.val - 1, by
    have hne : i.1 ≠ ⟨0, hn⟩ := i.2
    have hv : i.1.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    omega⟩
  invFun j := ⟨⟨j.val + 1, by omega⟩, by
    intro h0
    have := congrArg Fin.val h0
    simp at this⟩
  left_inv i := by
    have hne : i.1 ≠ ⟨0, hn⟩ := i.2
    have hv : i.1.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    ext; simp; omega
  right_inv j := by ext; simp

/-- Index equivalence dropping the first two basis coordinates `{0, 1}` from `Fin n` (`2 ≤ n`). -/
def tailTwoEquiv {n : ℕ} (hn : 2 ≤ n) :
    {i : Fin n // i ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n))} ≃ Fin (n - 2) where
  toFun i := ⟨i.1.val - 2, by
    have hne := i.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have h0 : i.1.val ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
    have h1 : i.1.val ≠ 1 := fun h ↦ hne.2 (Fin.ext h)
    omega⟩
  invFun j := ⟨⟨j.val + 2, by omega⟩, by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this,
      fun h ↦ by have := congrArg Fin.val h; simp at this⟩⟩
  left_inv i := by
    have hne := i.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have h0 : i.1.val ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
    have h1 : i.1.val ≠ 1 := fun h ↦ hne.2 (Fin.ext h)
    ext; simp; omega
  right_inv j := by ext; simp

@[simp] theorem tailOneEquiv_apply_val {n : ℕ} (hn : 1 ≤ n)
    (i : {i : Fin n // i ∉ ({⟨0, hn⟩} : Set (Fin n))}) :
    (tailOneEquiv hn i).val = i.1.val - 1 := by
  dsimp [tailOneEquiv]

@[simp] theorem tailOneEquiv_symm_apply_coe {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1)) :
    ((tailOneEquiv hn).symm j).1 = ⟨j.val + 1, by omega⟩ := by
  dsimp [tailOneEquiv]

@[simp] theorem tailTwoEquiv_apply_val {n : ℕ} (hn : 2 ≤ n)
    (i : {i : Fin n // i ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n))}) :
    (tailTwoEquiv hn i).val = i.1.val - 2 := by
  dsimp [tailTwoEquiv]

@[simp] theorem tailTwoEquiv_symm_apply_coe {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 2)) :
    ((tailTwoEquiv hn).symm j).1 = ⟨j.val + 2, by omega⟩ := by
  dsimp [tailTwoEquiv]

private theorem repr_quotientNaturalBasis_tailOne {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) K A)
    (hI : IsTwoSidedIdealSubmodule K (Submodule.span K (b '' ({⟨0, hn⟩} : Set (Fin n)))))
    (x : A) (k : Fin (n - 1)) :
    ((quotientNaturalBasis b hI).reindex (tailOneEquiv hn)).repr (idealQuotientMk hI x) k =
      b.repr x ⟨k.val + 1, by omega⟩ := by
  let q := (quotientNaturalBasis b hI).reindex (tailOneEquiv hn)
  have hx_eq : x - b.repr x ⟨0, hn⟩ • b ⟨0, hn⟩ =
      ∑ j : Fin (n - 1), b.repr x ⟨j.val + 1, by omega⟩ • b ⟨j.val + 1, by omega⟩ := by
    let e_sp := blockSplitEquiv (m := 1) (n := n) hn
    have h0_eq : e_sp (Sum.inl 0) = ⟨0, hn⟩ :=
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inl_val]; rfl)
    have hj_eq : ∀ j : Fin (n - 1), e_sp (Sum.inr j) = ⟨j.val + 1, by omega⟩ := fun j ↦
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inr_val]; omega)
    have hsplit : ∑ i : Fin n, b.repr x i • b i =
        b.repr x ⟨0, hn⟩ • b ⟨0, hn⟩ +
          ∑ j : Fin (n - 1), b.repr x ⟨j.val + 1, by omega⟩ • b ⟨j.val + 1, by omega⟩ := by
      rw [← Equiv.sum_comp e_sp, Fintype.sum_sum_type, Fin.sum_univ_one, h0_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hj_eq j]
    nth_rw 1 [← b.sum_repr x]
    rw [hsplit, add_sub_cancel_left]
  have hmk_sub :
      idealQuotientMk hI (x - b.repr x ⟨0, hn⟩ • b ⟨0, hn⟩) = idealQuotientMk hI x := by
    rw [map_sub, map_smul, (idealQuotientMk_eq_zero_iff hI (b ⟨0, hn⟩)).mpr
      (Submodule.subset_span ⟨⟨0, hn⟩, rfl, rfl⟩), smul_zero, sub_zero]
  have hsum_q : idealQuotientMk hI x =
      ∑ j : Fin (n - 1), b.repr x ⟨j.val + 1, by omega⟩ • q j := by
    rw [← hmk_sub, hx_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; congr 1
    simp only [q, Module.Basis.reindex_apply, quotientNaturalBasis_apply, tailOneEquiv,
      Equiv.coe_fn_symm_mk]
  conv_lhs => rw [hsum_q]
  rw [map_sum, finsupp_finset_sum_apply_crit, Finset.sum_eq_single k]
  · rw [map_smul, Finsupp.smul_apply, q.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [map_smul, Finsupp.smul_apply, q.repr_self, Finsupp.single_eq_of_ne hjk.symm,
      smul_eq_mul, mul_zero]
  · intro hni; exact (hni (Finset.mem_univ _)).elim

theorem structureMatrix_quotientNaturalBasis_tailOne {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) K A)
    (hI : IsTwoSidedIdealSubmodule K (Submodule.span K (b '' ({⟨0, hn⟩} : Set (Fin n)))))
    (j k : Fin (n - 1)) :
    structureMatrix ((quotientNaturalBasis b hI).reindex (tailOneEquiv hn)) j k =
      structureMatrix b ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  let q := (quotientNaturalBasis b hI).reindex (tailOneEquiv hn)
  have hqj : q j = idealQuotientMk hI (b ⟨j.val + 1, by omega⟩) := by
    simp only [q, Module.Basis.reindex_apply, quotientNaturalBasis_apply, tailOneEquiv,
      Equiv.coe_fn_symm_mk]
  rw [structureMatrix_apply, hqj, ← map_mul, repr_quotientNaturalBasis_tailOne hn b hI,
    structureMatrix_apply]

private theorem repr_quotientNaturalBasis_tailTwo {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) K A)
    (hI : IsTwoSidedIdealSubmodule K
      (Submodule.span K (b '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)))))
    (x : A) (k : Fin (n - 2)) :
    ((quotientNaturalBasis b hI).reindex (tailTwoEquiv hn)).repr (idealQuotientMk hI x) k =
      b.repr x ⟨k.val + 2, by omega⟩ := by
  let q := (quotientNaturalBasis b hI).reindex (tailTwoEquiv hn)
  have hx_eq :
      x - (b.repr x ⟨0, by omega⟩ • b ⟨0, by omega⟩ +
          b.repr x ⟨1, by omega⟩ • b ⟨1, by omega⟩) =
        ∑ j : Fin (n - 2), b.repr x ⟨j.val + 2, by omega⟩ • b ⟨j.val + 2, by omega⟩ := by
    let e_sp := blockSplitEquiv (m := 2) (n := n) hn
    have h0_eq : e_sp (Sum.inl 0) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inl_val]; rfl)
    have h1_eq : e_sp (Sum.inl 1) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inl_val]; rfl)
    have hj_eq : ∀ j : Fin (n - 2), e_sp (Sum.inr j) = ⟨j.val + 2, by omega⟩ := fun j ↦
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inr_val]; omega)
    have hsplit : ∑ i : Fin n, b.repr x i • b i =
        (b.repr x ⟨0, by omega⟩ • b ⟨0, by omega⟩ +
          b.repr x ⟨1, by omega⟩ • b ⟨1, by omega⟩) +
          ∑ j : Fin (n - 2), b.repr x ⟨j.val + 2, by omega⟩ • b ⟨j.val + 2, by omega⟩ := by
      rw [← Equiv.sum_comp e_sp, Fintype.sum_sum_type, Fin.sum_univ_two, h0_eq, h1_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hj_eq j]
    nth_rw 1 [← b.sum_repr x]
    rw [hsplit, add_sub_cancel_left]
  have hmk_sub :
      idealQuotientMk hI (x - (b.repr x ⟨0, by omega⟩ • b ⟨0, by omega⟩ +
          b.repr x ⟨1, by omega⟩ • b ⟨1, by omega⟩)) = idealQuotientMk hI x := by
    rw [map_sub, map_add, map_smul, map_smul]
    have h0 : idealQuotientMk hI (b ⟨0, by omega⟩) = 0 :=
      (idealQuotientMk_eq_zero_iff hI _).mpr
        (Submodule.subset_span ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩)
    have h1 : idealQuotientMk hI (b ⟨1, by omega⟩) = 0 :=
      (idealQuotientMk_eq_zero_iff hI _).mpr
        (Submodule.subset_span ⟨⟨1, by omega⟩, Or.inr rfl, rfl⟩)
    rw [h0, h1, smul_zero, smul_zero, add_zero, sub_zero]
  have hsum_q : idealQuotientMk hI x =
      ∑ j : Fin (n - 2), b.repr x ⟨j.val + 2, by omega⟩ • q j := by
    rw [← hmk_sub, hx_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; congr 1
    simp only [q, Module.Basis.reindex_apply, quotientNaturalBasis_apply, tailTwoEquiv,
      Equiv.coe_fn_symm_mk]
  conv_lhs => rw [hsum_q]
  rw [map_sum, finsupp_finset_sum_apply_crit, Finset.sum_eq_single k]
  · rw [map_smul, Finsupp.smul_apply, q.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [map_smul, Finsupp.smul_apply, q.repr_self, Finsupp.single_eq_of_ne hjk.symm,
      smul_eq_mul, mul_zero]
  · intro hni; exact (hni (Finset.mem_univ _)).elim

theorem structureMatrix_quotientNaturalBasis_tailTwo {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) K A)
    (hI : IsTwoSidedIdealSubmodule K
      (Submodule.span K (b '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)))))
    (j k : Fin (n - 2)) :
    structureMatrix ((quotientNaturalBasis b hI).reindex (tailTwoEquiv hn)) j k =
      structureMatrix b ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ := by
  let q := (quotientNaturalBasis b hI).reindex (tailTwoEquiv hn)
  have hqj : q j = idealQuotientMk hI (b ⟨j.val + 2, by omega⟩) := by
    simp only [q, Module.Basis.reindex_apply, quotientNaturalBasis_apply, tailTwoEquiv,
      Equiv.coe_fn_symm_mk]
  rw [structureMatrix_apply, hqj, ← map_mul, repr_quotientNaturalBasis_tailTwo hn b hI,
    structureMatrix_apply]

theorem isBlockLowerTriangularWithBlocks_tailOne_fwd {n : ℕ} {K : Type*}
    [Zero K] [One K] [Neg K] {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hM : IsBlockLowerTriangularWithBlocks M starts) (h0_not : 0 ∉ starts)
    (M_Q : Matrix (Fin (n - 1)) (Fin (n - 1)) K)
    (hMQ : ∀ j k : Fin (n - 1), M_Q j k = M ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩) :
    IsBlockLowerTriangularWithBlocks M_Q (starts.image (· - 1)) := by
  rcases hM with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
    have hs₀_pos : 0 < s₀ := Nat.pos_of_ne_zero fun h ↦ h0_not (h ▸ hs₀)
    obtain ⟨h_lt, h_not⟩ := h1 s₀ hs₀
    refine ⟨by omega, fun him ↦ ?_⟩
    rcases Finset.mem_image.mp him with ⟨s₁, hs₁, heq⟩
    have hs₁_pos : 0 < s₁ := Nat.pos_of_ne_zero fun h ↦ h0_not (h ▸ hs₁)
    have : s₁ = s₀ + 1 := by omega
    exact h_not (this ▸ hs₁)
  · intro j k hjk
    have hlt : (⟨j.val + 1, by omega⟩ : Fin n).val < (⟨k.val + 1, by omega⟩ : Fin n).val := by
      dsimp only; omega
    rcases h2 ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ hlt with
      ⟨s₀, hs₀, hj_eq, hk_eq⟩ | hzero
    · left
      have hs₀_pos : 0 < s₀ := Nat.pos_of_ne_zero fun h ↦ h0_not (h ▸ hs₀)
      refine ⟨s₀ - 1, Finset.mem_image_of_mem _ hs₀, ?_, ?_⟩ <;>
        (dsimp only at hj_eq hk_eq; omega)
    · right; rw [hMQ, hzero]
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, hs_eq⟩
    have hs₀_pos : 0 < s₀ := Nat.pos_of_ne_zero fun h ↦ h0_not (h ▸ hs₀)
    have hs₀_eq : s₀ = s.val + 1 := by omega
    obtain ⟨h_lt, m1, m2, m3, m4⟩ := h3 ⟨s.val + 1, by omega⟩ (hs₀_eq ▸ hs₀)
    dsimp only at h_lt
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hMQ]; exact m1
    · rw [hMQ]; convert m2 using 2
    · rw [hMQ]; convert m3 using 2
    · rw [hMQ]; convert m4 using 2
  · intro i hi_not hprev_not
    have hi1_not : (⟨i.val + 1, by omega⟩ : Fin n).val ∉ starts := fun hmem ↦
      hi_not (Finset.mem_image.mpr ⟨i.val + 1, hmem, by simp⟩)
    have hprev1_not : ¬ (0 < (⟨i.val + 1, by omega⟩ : Fin n).val ∧
        (⟨i.val + 1, by omega⟩ : Fin n).val - 1 ∈ starts) := by
      rintro ⟨_, hmem⟩
      by_cases hi0 : i.val = 0
      · exact h0_not (by simpa [hi0] using hmem)
      · exact hprev_not ⟨by omega, Finset.mem_image.mpr ⟨i.val, hmem, rfl⟩⟩
    rw [hMQ]; exact h4 ⟨i.val + 1, by omega⟩ hi1_not hprev1_not

theorem isBlockLowerTriangularWithBlocks_tailOne_bwd {n : ℕ} {K : Type*}
    [Zero K] [One K] [Neg K] (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) K}
    (h0_row : ∀ j : Fin n, M ⟨0, hn⟩ j = 0)
    {M_Q : Matrix (Fin (n - 1)) (Fin (n - 1)) K} {starts_Q : Finset ℕ}
    (hMQ : ∀ j k : Fin (n - 1), M_Q j k = M ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩)
    (hblocks_Q : IsBlockLowerTriangularWithBlocks M_Q starts_Q) :
    IsBlockLowerTriangularWithBlocks M (starts_Q.image (· + 1)) := by
  rcases hblocks_Q with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
    obtain ⟨h_lt, h_not⟩ := h1 s₀ hs₀
    refine ⟨by omega, fun him ↦ ?_⟩
    rcases Finset.mem_image.mp him with ⟨s₁, hs₁, heq⟩
    have : s₁ = s₀ + 1 := by omega
    exact h_not (this ▸ hs₁)
  · intro i j hij
    by_cases hi0 : i.val = 0
    · right
      have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hi_eq]; exact h0_row j
    · have hj_pos : 0 < j.val := by omega
      have hlt_Q : (⟨i.val - 1, by omega⟩ : Fin (n - 1)).val <
          (⟨j.val - 1, by omega⟩ : Fin (n - 1)).val := by dsimp only; omega
      rcases h2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hlt_Q with
        ⟨s₀, hs₀, hi_eq, hj_eq⟩ | hzero
      · left
        refine ⟨s₀ + 1, Finset.mem_image_of_mem _ hs₀, ?_, ?_⟩ <;>
          (dsimp only at hi_eq hj_eq; omega)
      · right
        have h1' := hMQ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
        rw [hzero] at h1'
        have hi_eq : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
        have hj_eq : (⟨(j.val - 1) + 1, by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
        rw [hi_eq, hj_eq] at h1'
        exact h1'.symm
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, hs_eq⟩
    have hs_pos : 0 < s.val := by omega
    have hs₀_eq : s₀ = s.val - 1 := by omega
    obtain ⟨h_lt, m1, m2, m3, m4⟩ := h3 ⟨s.val - 1, by omega⟩ (hs₀_eq ▸ hs₀)
    dsimp only at h_lt
    have hs1_lt : s.val + 1 < n := by omega
    have hm1 := hMQ ⟨s.val - 1, by omega⟩ ⟨s.val - 1, by omega⟩
    have hm2 := hMQ ⟨s.val - 1, by omega⟩ ⟨(s.val - 1) + 1, h_lt⟩
    have hm3 := hMQ ⟨(s.val - 1) + 1, h_lt⟩ ⟨s.val - 1, by omega⟩
    have hm4 := hMQ ⟨(s.val - 1) + 1, h_lt⟩ ⟨(s.val - 1) + 1, h_lt⟩
    have hs_f : (⟨(s.val - 1) + 1, by omega⟩ : Fin n) = s := Fin.ext (by simp; omega)
    have hs1_f : (⟨((s.val - 1) + 1) + 1, by omega⟩ : Fin n) = ⟨s.val + 1, hs1_lt⟩ :=
      Fin.ext (by simp; omega)
    rw [hs_f] at hm1 hm2 hm3
    rw [hs1_f] at hm2 hm3 hm4
    exact ⟨hs1_lt, hm1.symm.trans m1, hm2.symm.trans m2, hm3.symm.trans m3, hm4.symm.trans m4⟩
  · intro i hi_not hprev_not
    by_cases hi0 : i.val = 0
    · exact (Fin.ext hi0 : i = ⟨0, hn⟩) ▸ h0_row i
    · have hi1_not : i.val - 1 ∉ starts_Q := fun hmem ↦
        hi_not (Finset.mem_image.mpr ⟨i.val - 1, hmem, by omega⟩)
      have hprev1_not : ¬ (0 < i.val - 1 ∧ (i.val - 1) - 1 ∈ starts_Q) := by
        rintro ⟨hlt, hmem⟩
        exact hprev_not ⟨by omega, Finset.mem_image.mpr ⟨(i.val - 1) - 1, hmem, by omega⟩⟩
      have hm := hMQ ⟨i.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩
      have hz := h4 ⟨i.val - 1, by omega⟩ hi1_not hprev1_not
      rw [hz] at hm
      have hi_f : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      rw [hi_f] at hm
      exact hm.symm

theorem isBlockLowerTriangularWithBlocks_tailTwo_fwd {n : ℕ} {K : Type*}
    [Zero K] [One K] [Neg K] (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hM : IsBlockLowerTriangularWithBlocks M starts) (h0_in : 0 ∈ starts)
    (M_Q : Matrix (Fin (n - 2)) (Fin (n - 2)) K)
    (hMQ : ∀ j k : Fin (n - 2), M_Q j k = M ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩) :
    IsBlockLowerTriangularWithBlocks M_Q ((starts.erase 0).image (· - 2)) := by
  rcases hM with ⟨h1, h2, h3, h4⟩
  have h1_not : 1 ∉ starts := (h1 0 h0_in).2
  have hs_ge2 : ∀ s ∈ starts.erase 0, 2 ≤ s := fun s hs ↦ by
    rcases Finset.mem_erase.mp hs with ⟨hs0, hs_in⟩
    by_contra hlt
    have : s = 1 := by omega
    exact h1_not (this ▸ hs_in)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
    have hs₀_ge2 := hs_ge2 s₀ hs₀
    obtain ⟨h_lt, h_not⟩ := h1 s₀ (Finset.mem_of_mem_erase hs₀)
    refine ⟨by omega, fun him ↦ ?_⟩
    rcases Finset.mem_image.mp him with ⟨s₁, hs₁, heq⟩
    have hs₁_ge2 := hs_ge2 s₁ hs₁
    have : s₁ = s₀ + 1 := by omega
    exact h_not (this ▸ Finset.mem_of_mem_erase hs₁)
  · intro j k hjk
    have hlt : (⟨j.val + 2, by omega⟩ : Fin n).val < (⟨k.val + 2, by omega⟩ : Fin n).val := by
      dsimp only; omega
    rcases h2 ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ hlt with
      ⟨s₀, hs₀, hj_eq, hk_eq⟩ | hzero
    · left
      have hs₀_ne0 : s₀ ≠ 0 := by dsimp only at hj_eq; omega
      have hs₀_mem := Finset.mem_erase.mpr ⟨hs₀_ne0, hs₀⟩
      refine ⟨s₀ - 2, Finset.mem_image_of_mem _ hs₀_mem, ?_, ?_⟩ <;>
        (dsimp only at hj_eq hk_eq; omega)
    · right; rw [hMQ, hzero]
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, hs_eq⟩
    have hs₀_ge2 := hs_ge2 s₀ hs₀
    have hs₀_eq : s₀ = s.val + 2 := by omega
    obtain ⟨h_lt, m1, m2, m3, m4⟩ := h3 ⟨s.val + 2, by omega⟩
      (hs₀_eq ▸ Finset.mem_of_mem_erase hs₀)
    dsimp only at h_lt
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hMQ]; exact m1
    · rw [hMQ]; convert m2 using 2
    · rw [hMQ]; convert m3 using 2
    · rw [hMQ]; convert m4 using 2
  · intro i hi_not hprev_not
    have hi2_not : (⟨i.val + 2, by omega⟩ : Fin n).val ∉ starts := fun hmem ↦ by
      have hne0 : i.val + 2 ≠ 0 := by omega
      exact hi_not (Finset.mem_image.mpr ⟨i.val + 2, Finset.mem_erase.mpr ⟨hne0, hmem⟩, by simp⟩)
    have hprev2_not : ¬ (0 < (⟨i.val + 2, by omega⟩ : Fin n).val ∧
        (⟨i.val + 2, by omega⟩ : Fin n).val - 1 ∈ starts) := by
      rintro ⟨_, hmem⟩
      by_cases hi0 : i.val = 0
      · exact h1_not (by simpa [hi0] using hmem)
      · have hne0 : i.val + 1 ≠ 0 := by omega
        have hmem' : (⟨i.val + 2, by omega⟩ : Fin n).val - 1 = i.val + 1 := by simp
        rw [hmem'] at hmem
        exact hprev_not ⟨by omega, Finset.mem_image.mpr
          ⟨i.val + 1, Finset.mem_erase.mpr ⟨hne0, hmem⟩, by simp⟩⟩
    rw [hMQ]; exact h4 ⟨i.val + 2, by omega⟩ hi2_not hprev2_not

theorem isBlockLowerTriangularWithBlocks_tailTwo_bwd {n : ℕ} {K : Type*}
    [Zero K] [One K] [Neg K] (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) K}
    (h00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1) (h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 1)
    (h10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = -1) (h11 : M ⟨1, by omega⟩ ⟨1, by omega⟩ = -1)
    (h0_tail : ∀ j : Fin n, 2 ≤ j.val → M ⟨0, by omega⟩ j = 0)
    (h1_tail : ∀ j : Fin n, 2 ≤ j.val → M ⟨1, by omega⟩ j = 0)
    {M_Q : Matrix (Fin (n - 2)) (Fin (n - 2)) K} {starts_Q : Finset ℕ}
    (hMQ : ∀ j k : Fin (n - 2), M_Q j k = M ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩)
    (hblocks_Q : IsBlockLowerTriangularWithBlocks M_Q starts_Q) :
    IsBlockLowerTriangularWithBlocks M (insert 0 (starts_Q.image (· + 2))) := by
  rcases hblocks_Q with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | him
    · refine ⟨hn, fun hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hmem with h0 | him'
      · omega
      · rcases Finset.mem_image.mp him' with ⟨s₀, _, hs₀⟩; omega
    · rcases Finset.mem_image.mp him with ⟨s₀, hs₀, rfl⟩
      obtain ⟨h_lt, h_not⟩ := h1 s₀ hs₀
      refine ⟨by omega, fun hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hmem with h0 | him'
      · omega
      · rcases Finset.mem_image.mp him' with ⟨s₁, hs₁, heq⟩
        have : s₁ = s₀ + 1 := by omega
        exact h_not (this ▸ hs₁)
  · intro i j hij
    by_cases hi2 : i.val < 2
    · by_cases hj2 : j.val < 2
      · have hi0 : i.val = 0 := by omega
        have hj1 : j.val = 1 := by omega
        exact Or.inl ⟨0, Finset.mem_insert_self _ _, hi0, hj1⟩
      · right
        have hge : 2 ≤ j.val := by omega
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq]; exact h0_tail j hge
        · have hi1_val : i.val = 1 := by omega
          have hi1 : i = ⟨1, by omega⟩ := Fin.ext hi1_val
          rw [hi1]; exact h1_tail j hge
    · have hj_ge2 : 2 ≤ j.val := by omega
      have hlt_Q : (⟨i.val - 2, by omega⟩ : Fin (n - 2)).val <
          (⟨j.val - 2, by omega⟩ : Fin (n - 2)).val := by dsimp only; omega
      rcases h2 ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ hlt_Q with
        ⟨s₀, hs₀, hi_eq, hj_eq⟩ | hzero
      · left
        refine ⟨s₀ + 2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs₀), ?_, ?_⟩ <;>
          (dsimp only at hi_eq hj_eq; omega)
      · right
        have hm := hMQ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
        rw [hzero] at hm
        have hi_f : (⟨(i.val - 2) + 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
        have hj_f : (⟨(j.val - 2) + 2, by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
        rw [hi_f, hj_f] at hm
        exact hm.symm
  · intro s hs
    rcases Finset.mem_insert.mp hs with hs0 | him
    · have hs_f : s = ⟨0, by omega⟩ := Fin.ext hs0
      have hs1 : (⟨s.val + 1, by rw [hs0]; exact hn⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; exact congrArg (· + 1) hs0)
      refine ⟨by rw [hs0]; exact hn, ?_, ?_, ?_, ?_⟩
      · rw [hs_f]; exact h00
      · rw [hs1, hs_f]; exact h01
      · rw [hs1, hs_f]; exact h10
      · rw [hs1]; exact h11
    · rcases Finset.mem_image.mp him with ⟨s₀, hs₀, hs_eq⟩
      have hs_ge2 : 2 ≤ s.val := by omega
      have hs₀_eq : s₀ = s.val - 2 := by omega
      obtain ⟨h_lt, m1, m2, m3, m4⟩ := h3 ⟨s.val - 2, by omega⟩ (hs₀_eq ▸ hs₀)
      dsimp only at h_lt
      have hs1_lt : s.val + 1 < n := by omega
      have hm1 := hMQ ⟨s.val - 2, by omega⟩ ⟨s.val - 2, by omega⟩
      have hm2 := hMQ ⟨s.val - 2, by omega⟩ ⟨(s.val - 2) + 1, h_lt⟩
      have hm3 := hMQ ⟨(s.val - 2) + 1, h_lt⟩ ⟨s.val - 2, by omega⟩
      have hm4 := hMQ ⟨(s.val - 2) + 1, h_lt⟩ ⟨(s.val - 2) + 1, h_lt⟩
      have hs_f : (⟨(s.val - 2) + 2, by omega⟩ : Fin n) = s := Fin.ext (by simp; omega)
      have hs1_f : (⟨((s.val - 2) + 1) + 2, by omega⟩ : Fin n) = ⟨s.val + 1, hs1_lt⟩ :=
        Fin.ext (by simp; omega)
      rw [hs_f] at hm1 hm2 hm3
      rw [hs1_f] at hm2 hm3 hm4
      exact ⟨hs1_lt, hm1.symm.trans m1, hm2.symm.trans m2, hm3.symm.trans m3, hm4.symm.trans m4⟩
  · intro i hi_not hprev_not
    have hi_ge2 : 2 ≤ i.val := by
      by_contra hlt
      by_cases hi0 : i.val = 0
      · exact hi_not (hi0 ▸ Finset.mem_insert_self _ _)
      · have hi1 : i.val = 1 := by omega
        exact hprev_not ⟨by omega, by rw [hi1]; exact Finset.mem_insert_self _ _⟩
    have hi2_not : i.val - 2 ∉ starts_Q := fun hmem ↦
      hi_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.val - 2, hmem, by omega⟩))
    have hprev2_not : ¬ (0 < i.val - 2 ∧ (i.val - 2) - 1 ∈ starts_Q) := by
      rintro ⟨hlt, hmem⟩
      exact hprev_not ⟨by omega,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i.val - 2) - 1, hmem, by omega⟩)⟩
    have hm := hMQ ⟨i.val - 2, by omega⟩ ⟨i.val - 2, by omega⟩
    have hz := h4 ⟨i.val - 2, by omega⟩ hi2_not hprev2_not
    rw [hz] at hm
    have hi_f : (⟨(i.val - 2) + 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    rw [hi_f] at hm
    exact hm.symm

/-- Equivalence `Fin n ≃ ι` prepending `i₀` ahead of a quotient index equivalence `e_Q`. -/
noncomputable def prependOneEquiv {n : ℕ} {ι : Type*} [Fintype ι] (i₀ : ι)
    (e_Q : Fin (n - 1) ≃ {i : ι // i ∉ ({i₀} : Set ι)}) (hn : 1 ≤ n) : Fin n ≃ ι :=
  Equiv.ofBijective
    (fun k ↦ if h0 : k.val = 0 then i₀ else (e_Q ⟨k.val - 1, by omega⟩).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro k₁ k₂ heq
      dsimp only at heq
      have hnot : ∀ j : Fin (n - 1), (e_Q j).1 ≠ i₀ := fun j h ↦
        (e_Q j).2 (Set.mem_singleton_iff.mpr h)
      by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at heq
        exact absurd heq.symm (hnot _)
      · rw [dite_eq_right h1, dite_eq_left h2] at heq
        exact absurd heq (hnot _)
      · rw [dite_eq_right h1, dite_eq_right h2] at heq
        have hv := congrArg Fin.val (e_Q.injective (Subtype.ext heq))
        dsimp only at hv; exact Fin.ext (by omega),
      by
        classical
        have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
        have hcard : Fintype.card {i : ι // i ∉ ({i₀} : Set ι)} = n - 1 :=
          (Fintype.card_congr e_Q).symm.trans (Fintype.card_fin _)
        have hsub : Fintype.card {i : ι // i ∈ ({i₀} : Set ι)} = 1 := by
          rw [Fintype.card_subtype]
          convert Finset.card_singleton i₀
          ext i; simp
        have htot := Fintype.card_subtype_compl (fun i : ι ↦ i ∈ ({i₀} : Set ι))
        rw [Fintype.card_fin]; omega⟩)

theorem prependOneEquiv_zero {n : ℕ} {ι : Type*} [Fintype ι] (i₀ : ι)
    (e_Q : Fin (n - 1) ≃ {i : ι // i ∉ ({i₀} : Set ι)}) (hn : 1 ≤ n) :
    prependOneEquiv i₀ e_Q hn ⟨0, hn⟩ = i₀ := by
  dsimp [prependOneEquiv]

theorem prependOneEquiv_add_one {n : ℕ} {ι : Type*} [Fintype ι] (i₀ : ι)
    (e_Q : Fin (n - 1) ≃ {i : ι // i ∉ ({i₀} : Set ι)}) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    prependOneEquiv i₀ e_Q hn ⟨j.val + 1, by omega⟩ = (e_Q j).1 := by
  dsimp [prependOneEquiv]

/-- Equivalence `Fin n ≃ ι` prepending `(a, b_idx)` ahead of a quotient index equivalence `e_Q`. -/
noncomputable def prependTwoEquiv {n : ℕ} {ι : Type*} [Fintype ι] {a b_idx : ι} (hab : a ≠ b_idx)
    (e_Q : Fin (n - 2) ≃ {i : ι // i ∉ ({a, b_idx} : Set ι)}) (hn : 2 ≤ n) : Fin n ≃ ι :=
  Equiv.ofBijective
    (fun k ↦ if h0 : k.val = 0 then a else if h1 : k.val = 1 then b_idx
      else (e_Q ⟨k.val - 2, by omega⟩).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro k₁ k₂ heq
      dsimp only at heq
      have hnot_mem : ∀ j : Fin (n - 2),
          (e_Q j).1 ≠ a ∧ (e_Q j).1 ≠ b_idx := fun j ↦ by
        have h := (e_Q j).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact h
      by_cases h10 : k₁.val = 0 <;> by_cases h20 : k₂.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h10, dite_eq_right h20] at heq
        by_cases h21 : k₂.val = 1
        · rw [dite_eq_left h21] at heq; exact absurd heq hab
        · rw [dite_eq_right h21] at heq
          exact absurd heq.symm (hnot_mem _).1
      · rw [dite_eq_right h10, dite_eq_left h20] at heq
        by_cases h11 : k₁.val = 1
        · rw [dite_eq_left h11] at heq; exact absurd heq.symm hab
        · rw [dite_eq_right h11] at heq
          exact absurd heq (hnot_mem _).1
      · rw [dite_eq_right h10, dite_eq_right h20] at heq
        by_cases h11 : k₁.val = 1 <;> by_cases h21 : k₂.val = 1
        · exact Fin.ext (by omega)
        · rw [dite_eq_left h11, dite_eq_right h21] at heq
          exact absurd heq.symm (hnot_mem _).2
        · rw [dite_eq_right h11, dite_eq_left h21] at heq
          exact absurd heq (hnot_mem _).2
        · rw [dite_eq_right h11, dite_eq_right h21] at heq
          have hv := congrArg Fin.val (e_Q.injective (Subtype.ext heq))
          dsimp only at hv; exact Fin.ext (by omega),
      by
        classical
        have hcardQ : Fintype.card {i : ι // i ∉ ({a, b_idx} : Set ι)} = n - 2 :=
          (Fintype.card_congr e_Q).symm.trans (Fintype.card_fin _)
        have hsub : Fintype.card {i : ι // i ∈ ({a, b_idx} : Set ι)} = 2 := by
          rw [Fintype.card_subtype]
          convert Finset.card_pair hab
          ext i; simp
        have hle2 : 2 ≤ Fintype.card ι := by
          have h2 : ({a, b_idx} : Finset ι).card = 2 := Finset.card_pair hab
          exact h2 ▸ Finset.card_le_univ ({a, b_idx} : Finset ι)
        have hcomp := Fintype.card_subtype_compl (fun i : ι ↦ i ∈ ({a, b_idx} : Set ι))
        rw [Fintype.card_fin]; omega⟩)

theorem prependTwoEquiv_zero {n : ℕ} {ι : Type*} [Fintype ι] {a b_idx : ι} (hab : a ≠ b_idx)
    (e_Q : Fin (n - 2) ≃ {i : ι // i ∉ ({a, b_idx} : Set ι)}) (hn : 2 ≤ n) :
    prependTwoEquiv hab e_Q hn ⟨0, by omega⟩ = a := by
  dsimp [prependTwoEquiv]

theorem prependTwoEquiv_one {n : ℕ} {ι : Type*} [Fintype ι] {a b_idx : ι} (hab : a ≠ b_idx)
    (e_Q : Fin (n - 2) ≃ {i : ι // i ∉ ({a, b_idx} : Set ι)}) (hn : 2 ≤ n) :
    prependTwoEquiv hab e_Q hn ⟨1, by omega⟩ = b_idx := by
  dsimp [prependTwoEquiv]

theorem prependTwoEquiv_add_two {n : ℕ} {ι : Type*} [Fintype ι] {a b_idx : ι} (hab : a ≠ b_idx)
    (e_Q : Fin (n - 2) ≃ {i : ι // i ∉ ({a, b_idx} : Set ι)}) (hn : 2 ≤ n) (j : Fin (n - 2)) :
    prependTwoEquiv hab e_Q hn ⟨j.val + 2, by omega⟩ = (e_Q j).1 := by
  dsimp [prependTwoEquiv]
  exact congrArg (fun r ↦ (e_Q r).1) (Fin.ext (by dsimp; omega))

theorem structureMatrix_tailOne_unitsSMul_eq {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (b₀ : Module.Basis ι K A) (i₀ : ι)
    (hI : IsTwoSidedIdealSubmodule K (Submodule.span K (b₀ '' ({i₀} : Set ι))))
    (e_Q : Fin (n - 1) ≃ {i : ι // i ∉ ({i₀} : Set ι)}) (u_Q : Fin (n - 1) → Kˣ) (u₀ : Kˣ)
    (j k : Fin (n - 1)) :
    let e : Fin n ≃ ι := prependOneEquiv i₀ e_Q hn
    let u : Fin n → Kˣ := fun r ↦ if h0 : r.val = 0 then u₀ else u_Q ⟨r.val - 1, by omega⟩
    let f : Module.Basis (Fin n) K A := (b₀.reindex e.symm).unitsSMul u
    let q₀ := quotientNaturalBasis b₀ hI
    let f_Q : Module.Basis (Fin (n - 1)) K (IdealQuotient hI) :=
      (q₀.reindex e_Q.symm).unitsSMul u_Q
    structureMatrix f_Q j k =
      structureMatrix f ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  intro e u f q₀ f_Q
  have hf_tail : ∀ r : Fin (n - 1),
      idealQuotientMk hI (f ⟨r.val + 1, by omega⟩) = f_Q r := fun r ↦ by
    have h1 : f ⟨r.val + 1, by omega⟩ = (u_Q r : K) • b₀ (e_Q r).1 := by
      rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, prependOneEquiv_add_one]
      have hu : u ⟨r.val + 1, by omega⟩ = u_Q r := by dsimp [u]
      rw [hu]
    rw [h1, map_smul, ← quotientNaturalBasis_apply b₀ hI (e_Q r)]
    rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Units.smul_def]
  have hf0_zero : idealQuotientMk hI (f ⟨0, hn⟩) = 0 := by
    have h0 : f ⟨0, hn⟩ = (u₀ : K) • b₀ i₀ := by
      rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, prependOneEquiv_zero]
      have hu : u ⟨0, hn⟩ = u₀ := by dsimp [u]
      rw [hu]
    rw [h0, map_smul, (idealQuotientMk_eq_zero_iff hI (b₀ i₀)).mpr
      (Submodule.subset_span ⟨i₀, Set.mem_singleton i₀, rfl⟩), smul_zero]
  have hrepr : ∀ x : A, f_Q.repr (idealQuotientMk hI x) k = f.repr x ⟨k.val + 1, by omega⟩ := by
    intro x
    let e_sp := blockSplitEquiv (m := 1) (n := n) hn
    have h0_eq : e_sp (Sum.inl 0) = ⟨0, hn⟩ :=
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inl_val]; rfl)
    have hr_eq : ∀ r : Fin (n - 1), e_sp (Sum.inr r) = ⟨r.val + 1, by omega⟩ := fun r ↦
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inr_val]; omega)
    have hsplit : x = f.repr x ⟨0, hn⟩ • f ⟨0, hn⟩ +
        ∑ r : Fin (n - 1), f.repr x ⟨r.val + 1, by omega⟩ • f ⟨r.val + 1, by omega⟩ := by
      conv_lhs => rw [← f.sum_repr x, ← Equiv.sum_comp e_sp, Fintype.sum_sum_type, Fin.sum_univ_one]
      rw [h0_eq]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hr_eq r]
    have hmk : idealQuotientMk hI x =
        ∑ r : Fin (n - 1), f.repr x ⟨r.val + 1, by omega⟩ • f_Q r := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hf0_zero, smul_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, hf_tail r]
    rw [hmk, map_sum, finsupp_finset_sum_apply_crit, Finset.sum_eq_single k]
    · rw [map_smul, Finsupp.smul_apply, f_Q.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    · intro r _ hrk
      rw [map_smul, Finsupp.smul_apply, f_Q.repr_self, Finsupp.single_eq_of_ne hrk.symm,
        smul_eq_mul, mul_zero]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  rw [structureMatrix_apply, ← hf_tail j, ← map_mul, hrepr, structureMatrix_apply]

theorem structureMatrix_tailTwo_unitsSMul_eq {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    [Fintype ι] {n : ℕ} (hn : 2 ≤ n) (b₀ : Module.Basis ι K A) {a b_idx : ι} (hab : a ≠ b_idx)
    (hI : IsTwoSidedIdealSubmodule K (Submodule.span K (b₀ '' ({a, b_idx} : Set ι))))
    (e_Q : Fin (n - 2) ≃ {i : ι // i ∉ ({a, b_idx} : Set ι)}) (u_Q : Fin (n - 2) → Kˣ)
    (u₀ u₁ : Kˣ) (j k : Fin (n - 2)) :
    let e : Fin n ≃ ι := prependTwoEquiv hab e_Q hn
    let u : Fin n → Kˣ := fun r ↦
      if h0 : r.val = 0 then u₀
      else if h1 : r.val = 1 then u₁
      else u_Q ⟨r.val - 2, by omega⟩
    let f : Module.Basis (Fin n) K A := (b₀.reindex e.symm).unitsSMul u
    let q₀ := quotientNaturalBasis b₀ hI
    let f_Q : Module.Basis (Fin (n - 2)) K (IdealQuotient hI) :=
      (q₀.reindex e_Q.symm).unitsSMul u_Q
    structureMatrix f_Q j k =
      structureMatrix f ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ := by
  intro e u f q₀ f_Q
  have hf_tail : ∀ r : Fin (n - 2),
      idealQuotientMk hI (f ⟨r.val + 2, by omega⟩) = f_Q r := fun r ↦ by
    have h1 : f ⟨r.val + 2, by omega⟩ = (u_Q r : K) • b₀ (e_Q r).1 := by
      rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, prependTwoEquiv_add_two]
      have hu : u ⟨r.val + 2, by omega⟩ = u_Q r := by
        dsimp [u]; exact congrArg u_Q (Fin.ext (by dsimp; omega))
      rw [hu]
    rw [h1, map_smul, ← quotientNaturalBasis_apply b₀ hI (e_Q r)]
    rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Units.smul_def]
  have hf0_zero : idealQuotientMk hI (f ⟨0, by omega⟩) = 0 := by
    have h0 : f ⟨0, by omega⟩ = (u₀ : K) • b₀ a := by
      rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, prependTwoEquiv_zero]
      have hu : u ⟨0, by omega⟩ = u₀ := by dsimp [u]
      rw [hu]
    rw [h0, map_smul, (idealQuotientMk_eq_zero_iff hI (b₀ a)).mpr
      (Submodule.subset_span ⟨a, Set.mem_insert _ _, rfl⟩), smul_zero]
  have hf1_zero : idealQuotientMk hI (f ⟨1, by omega⟩) = 0 := by
    have h1 : f ⟨1, by omega⟩ = (u₁ : K) • b₀ b_idx := by
      rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, prependTwoEquiv_one]
      have hu : u ⟨1, by omega⟩ = u₁ := by dsimp [u]
      rw [hu]
    rw [h1, map_smul, (idealQuotientMk_eq_zero_iff hI (b₀ b_idx)).mpr
      (Submodule.subset_span ⟨b_idx, Or.inr rfl, rfl⟩), smul_zero]
  have hrepr : ∀ x : A, f_Q.repr (idealQuotientMk hI x) k = f.repr x ⟨k.val + 2, by omega⟩ := by
    intro x
    let e_sp := blockSplitEquiv (m := 2) (n := n) hn
    have h0_eq : e_sp (Sum.inl 0) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inl_val]; rfl)
    have h1_eq : e_sp (Sum.inl 1) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inl_val]; rfl)
    have hr_eq : ∀ r : Fin (n - 2), e_sp (Sum.inr r) = ⟨r.val + 2, by omega⟩ := fun r ↦
      Fin.ext (by dsimp [e_sp]; rw [blockSplitEquiv_inr_val]; omega)
    have hsplit : x = (f.repr x ⟨0, by omega⟩ • f ⟨0, by omega⟩ +
          f.repr x ⟨1, by omega⟩ • f ⟨1, by omega⟩) +
        ∑ r : Fin (n - 2), f.repr x ⟨r.val + 2, by omega⟩ • f ⟨r.val + 2, by omega⟩ := by
      conv_lhs => rw [← f.sum_repr x, ← Equiv.sum_comp e_sp, Fintype.sum_sum_type, Fin.sum_univ_two]
      rw [h0_eq, h1_eq]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hr_eq r]
    have hmk : idealQuotientMk hI x =
        ∑ r : Fin (n - 2), f.repr x ⟨r.val + 2, by omega⟩ • f_Q r := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_add, map_smul, map_smul, hf0_zero, hf1_zero,
        smul_zero, smul_zero, add_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, hf_tail r]
    rw [hmk, map_sum, finsupp_finset_sum_apply_crit, Finset.sum_eq_single k]
    · rw [map_smul, Finsupp.smul_apply, f_Q.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    · intro r _ hrk
      rw [map_smul, Finsupp.smul_apply, f_Q.repr_self, Finsupp.single_eq_of_ne hrk.symm,
        smul_eq_mul, mul_zero]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  rw [structureMatrix_apply, ← hf_tail j, ← map_mul, hrepr, structureMatrix_apply]

theorem twoDim_normalize_basis_pair {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hsolv : IsSolvable K A) {a₀ a₁ : A} (ha0 : a₀ * a₀ ≠ 0) (ha1 : a₁ * a₁ ≠ 0)
    (ha01 : a₀ * a₁ = 0) (ha10 : a₁ * a₀ = 0)
    (ha0_mem : a₀ * a₀ ∈ Submodule.span K {a₀, a₁})
    (hcol : ∃ c : K, a₁ * a₁ = c • (a₀ * a₀)) :
    ∃ u₀ u₁ : Kˣ,
      ((u₀ : K) • a₀) * ((u₀ : K) • a₀) = (u₀ : K) • a₀ + (u₁ : K) • a₁ ∧
      ((u₁ : K) • a₁) * ((u₁ : K) • a₁) = -((u₀ : K) • a₀ + (u₁ : K) • a₁) := by
  obtain ⟨c, hc⟩ := hcol
  have hc0 : c ≠ 0 := fun h0 ↦ ha1 (by rw [hc, h0, zero_smul])
  rcases Submodule.mem_span_pair.mp ha0_mem with ⟨α, β, hαβ⟩
  have hsq_eq : (a₀ * a₀) * (a₀ * a₀) = (α ^ 2 + c * β ^ 2) • (a₀ * a₀) := by
    calc (a₀ * a₀) * (a₀ * a₀)
        = (α • a₀ + β • a₁) * (α • a₀ + β • a₁) := by rw [← hαβ]
      _ = (α * α) • (a₀ * a₀) + (α * β) • (a₀ * a₁) +
            ((β * α) • (a₁ * a₀) + (β * β) • (a₁ * a₁)) := by
          rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
            smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (α ^ 2 + c * β ^ 2) • (a₀ * a₀) := by
          rw [ha01, ha10, hc, smul_zero, smul_zero, add_zero, zero_add, smul_smul, ← add_smul]
          congr 1; ring
  have hrel : α ^ 2 + c * β ^ 2 = 0 := by
    by_contra hne
    let u := (α ^ 2 + c * β ^ 2)⁻¹ • (a₀ * a₀)
    have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero hne) ha0
    have hu_sq : u * u = u := by
      dsimp only [u]
      rw [smul_mul_assoc, mul_smul_comm, hsq_eq, smul_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ hne, mul_one]
    exact not_isSolvable_of_isNonzeroIdempotent ⟨hu0, hu_sq⟩ hsolv
  have hβ0 : β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide), mul_zero, add_zero] at hrel
    have hα0 : α = 0 := mul_self_eq_zero.mp (sq α ▸ hrel)
    exact ha0 (by rw [← hαβ, hα0, h0, zero_smul, zero_smul, add_zero])
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide), zero_add, mul_eq_zero] at hrel
    exact hc0 (hrel.resolve_right (pow_ne_zero 2 hβ0))
  let u₀ : Kˣ := Units.mk0 α⁻¹ (inv_ne_zero hα0)
  let u₁ : Kˣ := Units.mk0 (β / α ^ 2) (div_ne_zero hβ0 (pow_ne_zero 2 hα0))
  refine ⟨u₀, u₁, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hαβ, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; dsimp [u₀]; field_simp [hα0]
    · congr 1; dsimp [u₀, u₁]; field_simp [hα0, hβ0]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc, smul_smul, ← hαβ, smul_add,
      smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
    have hc_eq : c = -(α ^ 2 / β ^ 2) := by
      field_simp [hβ0] at hrel ⊢; linear_combination hrel
    rw [hc_eq]
    congr 1
    · congr 1; dsimp [u₀, u₁]; field_simp [hα0, hβ0]
    · congr 1; dsimp [u₁]; field_simp [hα0, hβ0]

end QuotientShift

end Papers.arxiv_2502_05619
end
