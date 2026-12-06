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

public import Papers.arxiv_2502_05619.SolvableBlockNormalForm
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block-One Square Ideal, Quotient Nilpotency, and Codimension-1 Normal Form

Supporting infrastructure for **Theorem 6.3** of Ladra, Páez-Guillán,
and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras*
(`arXiv:2502.05619`):

- `blockOneSquareSubmodule` (`E₁²`): two-sided ideal property, `1`-dimensionality, containment
  in `squareSubmodule K A`, derived-square dimension drop in `A / E₁²`, and nilpotent evolution
  algebra structure on `A / E₁²` when `r = 1` and `d 0 = k 0 = 2`.
- Codimension-1 reduction (`inSolvableBlockFamily_hr1_hd0_of_codim`) and 2-dimensional block
  equivalence (`solvableOneDimDerived_equiv_maxIndexTwoDim_of_twoDim`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

section BlockQuotient

private theorem finsupp_finset_sum_apply_quot {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi => simp [Finset.sum_insert hi]

/-- Solvability of a nilpotent non-associative algebra. -/
theorem isSolvable_of_isNilpotent_blockQuot {R B : Type*} [CommSemiring R]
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

/-- Rank of the structure matrix of a natural basis equals `finrank K (squareSubmodule K A)`. -/
theorem rank_structureMatrix_eq_finrank_squareSubmodule_block {K A ι : Type*} [Field K]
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

private theorem finrank_map_mkQ_add_self_block {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] {J S : Submodule K A} (hJS : J ≤ S) :
    Module.finrank K ↥(S.map J.mkQ) + Module.finrank K ↥J = Module.finrank K ↥S := by
  let f := J.mkQ.domRestrict S
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrng : LinearMap.range f = S.map J.mkQ := by ext q; simp [f, Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K ↥J := by
    have hker_eq : LinearMap.ker f = J.comap S.subtype := by ext x; simp [f, Submodule.mem_comap]
    rw [hker_eq, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hJS)]
  rw [hrng, hker] at hrk; exact hrk

private theorem mul_self_block_idx_eq_smul_blockOneGen {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (hmat : structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L)
    (j : Fin (d ⟨0, hr⟩)) :
    let s₀ : Fin r := ⟨0, hr⟩
    let idx₀ : Fin (d s₀) → Fin n := fun l ↦ blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, l⟩))
    let w₀ : A := ∑ l : Fin (d s₀), if l.val < k s₀ then b (idx₀ l) else 0
    b (idx₀ j) * b (idx₀ j) = lam s₀ j • w₀ := by
  intro s₀ idx₀ w₀
  rw [mul_self_eq_sum_structureMatrix b (idx₀ j), ← Equiv.sum_comp (blockSplitEquiv hm),
    Fintype.sum_sum_type]
  have hr0 : (∑ v : Fin (n - ∑ s, d s),
      structureMatrix b (idx₀ j) (blockSplitEquiv hm (Sum.inr v)) •
        b (blockSplitEquiv hm (Sum.inr v))) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      dsimp only [idx₀]
      rw [hmat, solvableBlockLowerMatrix_inl_inr, zero_smul]
  rw [hr0, add_zero, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma,
    Finset.sum_eq_single s₀]
  · dsimp only [w₀]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [idx₀]
    rw [hmat, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
    simp only [↓reduceIte]
    by_cases hl : l.val < k s₀ <;> simp [hl]
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    dsimp only [idx₀]
    rw [hmat, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
    simp [Ne.symm hs']
  · intro hni; exact (hni (Finset.mem_univ s₀)).elim

/-- The `1`-dimensional square submodule `E₁²` of the first diagonal block `E₁` relative to a
block lower-triangular basis `b` for `F(E₁, …, Eᵣ)` (`Definition 2.2`). -/
@[expose] noncomputable def blockOneSquareSubmodule {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ)
    (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A) : Submodule K A :=
  let s₀ : Fin r := ⟨0, hr⟩
  Submodule.span K
    {∑ j : Fin (d s₀),
      if j.val < k s₀ then b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩))) else 0}

/-- Definitional unfolding lemma for `blockOneSquareSubmodule`. -/
theorem blockOneSquareSubmodule_def {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ) (hm : ∑ s, d s ≤ n)
    (b : Module.Basis (Fin n) K A) :
    blockOneSquareSubmodule hr d k hm b =
      Submodule.span K
        {∑ j : Fin (d ⟨0, hr⟩),
          if j.val < k ⟨0, hr⟩ then
            b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨⟨0, hr⟩, j⟩)))
          else 0} := rfl

/-- In `F(E₁, …, Eᵣ)`, `blockOneSquareSubmodule hr d k hm b` (`E₁²`) is a two-sided ideal of `A`.
-/
theorem isTwoSidedIdealSubmodule_blockOneSquareSubmodule {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (hb : IsNaturalBasis b)
    (hmat : structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L) :
    IsTwoSidedIdealSubmodule K (blockOneSquareSubmodule hr d k hm b) := by
  let s₀ : Fin r := ⟨0, hr⟩
  let idx₀ : Fin (d s₀) → Fin n := fun l ↦ blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, l⟩))
  let w₀ : A := ∑ l : Fin (d s₀), if l.val < k s₀ then b (idx₀ l) else 0
  have hmul_b : ∀ i : Fin n, b i * w₀ ∈ blockOneSquareSubmodule hr d k hm b := by
    intro i
    rw [blockOneSquareSubmodule_def]
    by_cases hex : ∃ j : Fin (d s₀), j.val < k s₀ ∧ i = idx₀ j
    · obtain ⟨j, hj, rfl⟩ := hex
      have hprod : b (idx₀ j) * w₀ = b (idx₀ j) * b (idx₀ j) := by
        dsimp only [w₀]; rw [Finset.mul_sum, Finset.sum_eq_single j]
        · simp [hj]
        · intro l _ hne
          by_cases hl : l.val < k s₀
          · have hidx_ne : idx₀ j ≠ idx₀ l := fun h ↦ by
              have hsig := finSigmaFinEquiv.injective
                (Sum.inl.inj ((blockSplitEquiv hm).injective h))
              exact hne.symm (eq_of_heq (Sigma.mk.inj hsig).2)
            simp [hl, hb _ _ hidx_ne]
          · simp [hl]
        · intro hni; exact (hni (Finset.mem_univ j)).elim
      rw [hprod, mul_self_block_idx_eq_smul_blockOneGen hr d k hk1 hkd lam hm b C L hmat j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · push Not at hex
      have hprod : b i * w₀ = 0 := by
        dsimp only [w₀]; rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : l.val < k s₀
        · simp [hl, hb _ _ (hex l hl)]
        · simp [hl, mul_zero]
      rw [hprod]; exact Submodule.zero_mem _
  have hleft : ∀ x y : A, y ∈ blockOneSquareSubmodule hr d k hm b →
      x * y ∈ blockOneSquareSubmodule hr d k hm b := by
    intro x y hy
    rw [blockOneSquareSubmodule_def] at hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
    rw [← b.sum_repr x, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmul_b i))
  exact ⟨hleft, fun x hx y ↦ hb.comm x y ▸ hleft y x hx⟩

/-- `blockOneSquareSubmodule hr d k hm b` (`E₁²`) has dimension `1` whenever `1 ≤ k 0 ≤ d 0`. -/
theorem finrank_blockOneSquareSubmodule {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ)
    (hk1 : 1 ≤ k ⟨0, hr⟩) (hkd : k ⟨0, hr⟩ ≤ d ⟨0, hr⟩) (hm : ∑ s, d s ≤ n)
    (b : Module.Basis (Fin n) K A) :
    Module.finrank K ↥(blockOneSquareSubmodule hr d k hm b) = 1 := by
  let s₀ : Fin r := ⟨0, hr⟩
  let idx₀ : Fin (d s₀) → Fin n := fun l ↦ blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, l⟩))
  let w₀ : A := ∑ l : Fin (d s₀), if l.val < k s₀ then b (idx₀ l) else 0
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    let j₀ : Fin (d s₀) := ⟨0, lt_of_lt_of_le hk1 hkd⟩
    have hc := congrArg (fun x ↦ b.repr x (idx₀ j₀)) h0
    rw [map_zero, Finsupp.zero_apply] at hc
    dsimp only [w₀] at hc
    rw [map_sum, finsupp_finset_sum_apply_quot, Finset.sum_eq_single j₀] at hc
    · have hj0 : j₀.val < k s₀ := by dsimp [j₀]; exact hk1
      simp only [hj0, ↓reduceIte, b.repr_self, Finsupp.single_eq_same] at hc
      exact one_ne_zero hc
    · intro l _ hlj
      by_cases hl : l.val < k s₀
      · have hne : idx₀ l ≠ idx₀ j₀ := fun h ↦ by
          have hsig := finSigmaFinEquiv.injective (Sum.inl.inj ((blockSplitEquiv hm).injective h))
          exact hlj (eq_of_heq (Sigma.mk.inj hsig).2)
        simp only [hl, ↓reduceIte]
        rw [b.repr_self, Finsupp.single_eq_of_ne' hne]
      · simp [hl]
    · intro hni; exact (hni (Finset.mem_univ j₀)).elim
  rw [blockOneSquareSubmodule_def]
  exact finrank_span_singleton hw₀_ne

/-- When the first block `E₁` has a nonzero structure constant (`∃ j, lam 0 j ≠ 0`),
`E₁² = blockOneSquareSubmodule hr d k hm b` is contained in `squareSubmodule K A`. -/
theorem blockOneSquareSubmodule_le_squareSubmodule {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ)
    (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
    (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (hmat : structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L)
    (hlam0 : ∃ j : Fin (d ⟨0, hr⟩), lam ⟨0, hr⟩ j ≠ 0) :
    blockOneSquareSubmodule hr d k hm b ≤ squareSubmodule K A := by
  obtain ⟨j, hj⟩ := hlam0
  rw [blockOneSquareSubmodule_def, Submodule.span_singleton_le_iff_mem]
  have hmul := mul_self_block_idx_eq_smul_blockOneGen hr d k hk1 hkd lam hm b C L hmat j
  have hinv : (lam ⟨0, hr⟩ j)⁻¹ •
      (b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨⟨0, hr⟩, j⟩))) *
        b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨⟨0, hr⟩, j⟩)))) =
      ∑ l : Fin (d ⟨0, hr⟩),
        if l.val < k ⟨0, hr⟩ then
          b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨⟨0, hr⟩, l⟩)))
        else 0 := by
    rw [hmul, smul_smul, inv_mul_cancel₀ hj, one_smul]
  rw [← hinv]
  exact Submodule.smul_mem _ _ (mul_mem_squareSubmodule _ _)

/-- Dimension formula for the derived square of `A / E₁²` when `E₁² ≤ A²`. -/
theorem finrank_squareSubmodule_idealQuotient_eq {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ)
    (hk1 : 1 ≤ k ⟨0, hr⟩) (hkd : k ⟨0, hr⟩ ≤ d ⟨0, hr⟩)
    (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
    (hI : IsTwoSidedIdealSubmodule K (blockOneSquareSubmodule hr d k hm b))
    (hI_le : blockOneSquareSubmodule hr d k hm b ≤ squareSubmodule K A) :
    Module.finrank K ↥(squareSubmodule K (IdealQuotient hI)) + 1 =
      Module.finrank K ↥(squareSubmodule K A) := by
  let π := idealQuotientMk hI
  let f : A →ₗ[K] IdealQuotient hI := π
  have hsq_eq : squareSubmodule K (IdealQuotient hI) = (squareSubmodule K A).map f := by
    refine le_antisymm ?_ ?_
    · rw [squareSubmodule_def, mulSubmodule_le_iff]
      intro q₁ _ q₂ _
      obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI q₁
      obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hI q₂
      change π x * π y ∈ (squareSubmodule K A).map f
      rw [← map_mul π]
      exact Submodule.mem_map.mpr ⟨x * y, mul_mem_squareSubmodule x y, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, squareSubmodule_def, mulSubmodule_le_iff]
      intro x _ y _
      rw [Submodule.mem_comap]
      change π (x * y) ∈ squareSubmodule K (IdealQuotient hI)
      rw [map_mul π]
      exact mul_mem_squareSubmodule (π x) (π y)
  have hdim_I := finrank_blockOneSquareSubmodule hr d k hk1 hkd hm b
  have htot := finrank_map_mkQ_add_self_block hI_le
  rw [← toLinearMap_idealQuotientMk hI] at htot
  have hmap_dim :
      Module.finrank K ↥(squareSubmodule K (IdealQuotient hI)) =
        Module.finrank K ↥((squareSubmodule K A).map f) :=
    congrArg (fun S : Submodule K (IdealQuotient hI) ↦ Module.finrank K ↥S) hsq_eq
  rw [hdim_I, ← hmap_dim] at htot
  exact htot

/-- When `r = 1`, `d 0 = 2`, and `k 0 = 2`, the quotient `A / E₁²` is a nilpotent evolution
algebra. -/
theorem isNilpotent_idealQuotient_blockOneSquare {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {r n : ℕ} (hr : 1 ≤ r) (d k : Fin r → ℕ) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
    (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
    (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
    (hb : IsNaturalBasis b) (hr1 : r = 1) (hd0 : d ⟨0, hr⟩ = 2) (hk0 : k ⟨0, hr⟩ = 2)
    (hL : ∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0)
    (hmat : structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L)
    (hI : IsTwoSidedIdealSubmodule K (blockOneSquareSubmodule hr d k hm b)) :
    IsEvolutionAlgebra K (IdealQuotient hI) ∧ IsNilpotent K (IdealQuotient hI) := by
  refine ⟨isEvolutionAlgebra_idealQuotient (IsEvolutionAlgebra.of_basis b hb) hI, ?_⟩
  let s₀ : Fin r := ⟨0, hr⟩
  have hds0 : d s₀ = 2 := hd0
  have hks0 : k s₀ = 2 := hk0
  have hsum_d : ∑ s : Fin r, d s = 2 := by
    have huniv : (Finset.univ : Finset (Fin r)) = {s₀} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, s₀]; omega
    rw [huniv, Finset.sum_singleton]; exact hds0
  have hn2 : 2 ≤ n := hsum_d ▸ hm
  have hidx0 : blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨0, by omega⟩⟩)) =
      ⟨0, by omega⟩ := by
    ext; rw [blockSplitEquiv_inl_val, finSigmaFinEquiv_apply]; simp [s₀]
  have hidx1 : blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨1, by omega⟩⟩)) =
      ⟨1, by omega⟩ := by
    ext; rw [blockSplitEquiv_inl_val, finSigmaFinEquiv_apply]; simp [s₀]
  have hw0_eq :
      (∑ j : Fin (d s₀),
        if j.val < k s₀ then
          b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩)))
        else 0) =
      b ⟨0, by omega⟩ + b ⟨1, by omega⟩ := by
    have hsum_cast : (∑ j : Fin (d s₀),
        if j.val < k s₀ then
          b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩)))
        else 0) =
        ∑ a : Fin 2,
          if a.val < k s₀ then
            b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨a.val, by omega⟩⟩)))
          else 0 := by
      refine (Equiv.sum_comp (finCongr hd0).symm _).symm.trans ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hj : (finCongr hd0).symm a = ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [hj]
    rw [hsum_cast, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, show (0 : ℕ) < k s₀ by omega,
      show (1 : ℕ) < k s₀ by omega, ↓reduceIte, hidx0, hidx1]
  let π := idealQuotientMk hI
  have hw0_ker : π (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) = 0 := by
    rw [idealQuotientMk_eq_zero_iff, blockOneSquareSubmodule_def]
    change b ⟨0, by omega⟩ + b ⟨1, by omega⟩ ∈ Submodule.span K {_}
    rw [hw0_eq]; exact Submodule.subset_span rfl
  let q : Fin (n - 1) → IdealQuotient hI := fun i ↦ π (b ⟨i.val + 1, by omega⟩)
  have hq_li : LinearIndependent K q := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : π (∑ i : Fin (n - 1), c i • b ⟨i.val + 1, by omega⟩) = 0 := by
      rw [map_sum]; simp_rw [map_smul]; exact hc
    rw [idealQuotientMk_eq_zero_iff, blockOneSquareSubmodule_def] at h0
    change ∑ i : Fin (n - 1), c i • b ⟨i.val + 1, by omega⟩ ∈ Submodule.span K {_} at h0
    rw [hw0_eq] at h0
    rcases Submodule.mem_span_singleton.mp h0 with ⟨α, hα⟩
    have hα0 : α = 0 := by
      have hcoord := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) hα
      rw [map_smul, map_sum, map_add, b.repr_self, b.repr_self, Finsupp.smul_apply,
        Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
          (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
        add_zero, smul_eq_mul, mul_one, finsupp_finset_sum_apply_quot] at hcoord
      have hlhs : (∑ i : Fin (n - 1),
          (b.repr (c i • b ⟨i.val + 1, by omega⟩)) ⟨0, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero]
      exact hcoord.trans hlhs
    rw [hα0, zero_smul] at hα
    intro j
    have hc_j := congrArg (fun x ↦ b.repr x ⟨j.val + 1, by omega⟩) hα.symm
    rw [map_zero, Finsupp.zero_apply, map_sum, finsupp_finset_sum_apply_quot,
      Finset.sum_eq_single j] at hc_j
    · simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hc_j
      exact hc_j
    · intro i _ hij
      have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
        intro h; apply hij; ext; have := congrArg Fin.val h; simp at this; omega
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero]
    · intro hni; exact (hni (Finset.mem_univ j)).elim
  have hq_span : ⊤ ≤ Submodule.span K (Set.range q) := by
    intro y _
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI y
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
      have hneg : π (b ⟨0, by omega⟩) = -q ⟨0, by omega⟩ := by
        have hadd : π (b ⟨0, by omega⟩) + π (b ⟨1, by omega⟩) = 0 := by
          rw [← map_add]; exact hw0_ker
        exact eq_neg_of_add_eq_zero_left hadd
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
    · have hj_eq : π (b j) = q ⟨j.val - 1, by omega⟩ := by
        dsimp [q]; congr 2; ext; simp; omega
      rw [hj_eq]
      exact Submodule.subset_span ⟨⟨j.val - 1, by omega⟩, rfl⟩
  let qBas : Module.Basis (Fin (n - 1)) K (IdealQuotient hI) := Module.Basis.mk hq_li hq_span
  have hq_apply : ∀ i : Fin (n - 1), qBas i = q i :=
    congrFun (Module.Basis.coe_mk hq_li hq_span)
  have hq_nat : IsNaturalBasis qBas := fun i j hij ↦ by
    rw [hq_apply i, hq_apply j]
    dsimp [q]
    have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; simp at this; omega
    rw [← map_mul, hb _ _ hne, map_zero]
  have hq_low : ∀ i j : Fin (n - 1), i ≤ j → structureMatrix qBas i j = 0 := by
    intro i j hij
    rw [structureMatrix_apply, hq_apply i]
    dsimp [q]
    by_cases hi0 : i.val = 0
    · have hi_eq : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hw0_mem :
          (∑ l : Fin (d s₀),
            if l.val < k s₀ then
              b (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s₀, l⟩)))
            else 0) ∈ blockOneSquareSubmodule hr d k hm b := by
        rw [blockOneSquareSubmodule_def]; exact Submodule.subset_span rfl
      rw [hi_eq, ← map_mul, ← hidx1,
        mul_self_block_idx_eq_smul_blockOneGen hr d k hk1 hkd lam hm b C L hmat ⟨1, by omega⟩,
        map_smul, (idealQuotientMk_eq_zero_iff hI _).mpr hw0_mem, smul_zero, map_zero,
        Finsupp.zero_apply]
    · have hj_pos : 1 ≤ j.val := by have := Fin.le_def.mp hij; omega
      let u : Fin (n - ∑ s, d s) := ⟨i.val - 1, by rw [hsum_d]; omega⟩
      have hbr_u : (blockSplitEquiv hm (Sum.inr u)).val = 2 + u.val :=
        (blockSplitEquiv_inr_val hm u).trans (congrArg (· + u.val) hsum_d)
      have hi_eq : (⟨i.val + 1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inr u) :=
        Fin.ext (by dsimp [u] at hbr_u ⊢; omega)
      rw [hi_eq, ← map_mul, mul_self_eq_sum_structureMatrix b _, map_sum]
      simp_rw [map_smul]
      rw [map_sum, finsupp_finset_sum_apply_quot, ← Equiv.sum_comp (blockSplitEquiv hm),
        Fintype.sum_sum_type]
      have hl_zero : (∑ a : Fin (∑ s, d s),
          (qBas.repr (structureMatrix b (blockSplitEquiv hm (Sum.inr u))
            (blockSplitEquiv hm (Sum.inl a)) • π (b (blockSplitEquiv hm (Sum.inl a))))) j) =
          0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have ha_lt : a.val < 2 := hsum_d ▸ a.isLt
        have hba : π (b (blockSplitEquiv hm (Sum.inl a))) =
            if a.val = 0 then -qBas ⟨0, by omega⟩ else qBas ⟨0, by omega⟩ := by
          by_cases ha0 : a.val = 0
          · have ha_eq : blockSplitEquiv hm (Sum.inl a) = ⟨0, by omega⟩ := by
              ext; rw [blockSplitEquiv_inl_val]; exact ha0
            have hadd : π (b ⟨0, by omega⟩) + π (b ⟨1, by omega⟩) = 0 := by
              rw [← map_add]; exact hw0_ker
            simp only [ha0, ↓reduceIte, ha_eq, hq_apply]
            exact eq_neg_of_add_eq_zero_left hadd
          · have ha1 : a.val = 1 := by omega
            have ha_eq :
                blockSplitEquiv hm (Sum.inl a) = ⟨1, Nat.lt_of_lt_of_le (by decide) hn2⟩ :=
              Fin.ext ((blockSplitEquiv_inl_val hm a).trans ha1)
            simp only [ha0, ↓reduceIte, ha_eq, hq_apply]
            rfl
        have hj_ne0 : (⟨0, by omega⟩ : Fin (n - 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hba, map_smul, Finsupp.smul_apply, smul_eq_mul]
        split_ifs
        · rw [map_neg, qBas.repr_self, Finsupp.neg_apply, Finsupp.single_eq_of_ne' hj_ne0]; ring
        · rw [qBas.repr_self, Finsupp.single_eq_of_ne' hj_ne0]; ring
      rw [hl_zero, zero_add]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hv_sum : v.val + ∑ s, d s < n := by have := v.isLt; omega
      have hv_eq2 : v.val + 2 = v.val + ∑ s, d s := congrArg (v.val + ·) hsum_d.symm
      have hv_lt : v.val + 1 < n - 1 := by omega
      let v' : Fin (n - 1) := ⟨v.val + 1, hv_lt⟩
      have hbr_v : (blockSplitEquiv hm (Sum.inr v)).val = 2 + v.val :=
        (blockSplitEquiv_inr_val hm v).trans (congrArg (· + v.val) hsum_d)
      have hidx_v : blockSplitEquiv hm (Sum.inr v) = ⟨v'.val + 1, by dsimp [v']; omega⟩ :=
        Fin.ext (hbr_v.trans (show 2 + v.val = v'.val + 1 by dsimp [v']; omega))
      have hv_eq : π (b (blockSplitEquiv hm (Sum.inr v))) = qBas v' := by
        rw [hq_apply, hidx_v]
      rw [map_smul, hv_eq, qBas.repr_self, Finsupp.smul_apply, smul_eq_mul]
      by_cases huv_eq : v' = j
      · have huv : u ≤ v := by
          have hv_val := congrArg Fin.val huv_eq
          have := Fin.le_def.mp hij
          exact Fin.le_def.mpr (by dsimp [u, v'] at *; omega)
        rw [hmat, solvableBlockLowerMatrix_inr_inr, hL u v huv, zero_mul]
      · rw [Finsupp.single_eq_of_ne' huv_eq, mul_zero]
  rw [isNilpotent_iff_exists_strictlyUpperTriangular qBas hq_nat]
  let e₀ : Fin (n - 1) ≃ Fin (n - 1) :=
    { toFun := fun i ↦ ⟨n - 2 - i.val, by omega⟩
      invFun := fun i ↦ ⟨n - 2 - i.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
  refine ⟨e₀.trans (finCongr (Fintype.card_fin _).symm), fun i j hne ↦ ?_⟩
  have hnot : ¬ (i ≤ j) := fun hij ↦ hne (hq_low i j hij)
  have hlt : j < i := lt_of_not_ge hnot
  exact Fin.lt_def.mpr
    (by change (e₀ i).val < (e₀ j).val; dsimp [e₀]; have := Fin.lt_def.mp hlt; omega)

/-- In `F(E₁, …, Eᵣ)` with non-nilpotent blocks, `finrank (squareSubmodule K A) = finrank K A - 1`
forces `r = 1` and `d 0 = 2`. -/
theorem inSolvableBlockFamily_hr1_hd0_of_codim
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hblk_nonnil : ∀ s, ∃ j : Fin (d s), j.val < k s ∧ lam s j ≠ 0)
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam)
    (hcodim : Module.finrank K (squareSubmodule K A) = Module.finrank K A - 1) :
    r = 1 ∧ d ⟨0, hr⟩ = 2 := by
  have hd_ge2 : ∀ s : Fin r, 2 ≤ d s := by
    intro s
    obtain ⟨j₀, hj₀, hlam₀⟩ := hblk_nonnil s
    have hsum := (hlam s).2
    have hex : ∃ j₁ : Fin (d s), j₁.val < k s ∧ j₁ ≠ j₀ := by
      by_contra hall; push Not at hall
      have hseq : ∑ j : Fin (d s) with j.val < k s, lam s j = lam s j₀ := by
        rw [Finset.sum_eq_single j₀]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (hne (hall j hj)).elim
        · intro hni; exfalso; apply hni; simp [hj₀]
      rw [hseq] at hsum; exact hlam₀ hsum
    obtain ⟨j₁, hj₁, hne⟩ := hex
    have : j₀.val ≠ j₁.val := fun h ↦ hne (Fin.ext h).symm
    have := hkd s; omega
  obtain ⟨n₀, hm₀, b₀, C₀, L₀, hb₀, _, hmat₀⟩ := hF
  have hfin_eq : Module.finrank K A = n₀ := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  let m := ∑ s : Fin r, d s
  let w : Fin r → A := fun s ↦ ∑ j : Fin (d s),
    if j.val < k s then b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) else 0
  let g : Fin r ⊕ Fin (n₀ - m) → A := Sum.elim w
    (fun u ↦ b₀ (blockSplitEquiv hm₀ (Sum.inr u)) * b₀ (blockSplitEquiv hm₀ (Sum.inr u)))
  have hsq_le : squareSubmodule K A ≤ Submodule.span K (Set.range g) := by
    rw [squareSubmodule_eq_span_mul_self b₀ hb₀, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; dsimp only
    obtain ⟨wi, rfl⟩ := (blockSplitEquiv hm₀).surjective i
    rcases wi with idx | u
    · obtain ⟨⟨s, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
      have hsq : b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) *
          b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) = lam s j • w s := by
        rw [mul_self_eq_sum_structureMatrix b₀ _,
          ← Equiv.sum_comp (blockSplitEquiv hm₀), Fintype.sum_sum_type]
        have hr0 : (∑ v : Fin (n₀ - m),
            structureMatrix b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))
              (blockSplitEquiv hm₀ (Sum.inr v)) •
              b₀ (blockSplitEquiv hm₀ (Sum.inr v))) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            rw [hmat₀, solvableBlockLowerMatrix_inl_inr, zero_smul]
        rw [hr0, add_zero, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
        rw [Finset.sum_eq_single s]
        · dsimp [w]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← structureMatrix_apply b₀, hmat₀, solvableBlockLowerMatrix_inl_inl,
            solvableBlockDiagMatrix_apply_sigma]
          simp only [↓reduceIte]
          by_cases hl : l.val < k s <;> simp [hl]
        · intro s' _ hs'
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [hmat₀, solvableBlockLowerMatrix_inl_inl,
            solvableBlockDiagMatrix_apply_sigma]
          simp [Ne.symm hs']
        · intro hni; exact (hni (Finset.mem_univ s)).elim
      rw [hsq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl s, rfl⟩)
    · exact Submodule.subset_span ⟨Sum.inr u, rfl⟩
  have hle_g := finrank_range_le_card (R := K) g
  rw [Set.finrank, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle_g
  have hfin_le := (Submodule.finrank_mono hsq_le).trans hle_g
  rw [hcodim, hfin_eq] at hfin_le
  have hm_ge : 2 * r ≤ m := by
    calc 2 * r = ∑ _ : Fin r, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ s : Fin r, d s := Finset.sum_le_sum fun s _ ↦ hd_ge2 s
  have hr1 : r = 1 := by omega
  have hm_eq : m = d ⟨0, hr⟩ := by
    have huniv : (Finset.univ : Finset (Fin r)) = {⟨0, hr⟩} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
    dsimp [m]; rw [huniv, Finset.sum_singleton]
  have := hd_ge2 ⟨0, hr⟩
  exact ⟨hr1, by omega⟩

/-- Equivalence of any non-nilpotent `2`-dimensional `solvableOneDimDerived` block with
`OfMatrix (maxIndexTwoDimMatrix K)`. -/
theorem solvableOneDimDerived_equiv_maxIndexTwoDim_of_twoDim
    {K : Type*} [Field K] {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (lam : Fin d → K) (hd2 : d = 2)
    (hnonnil : ∃ j : Fin d, j.val < k ∧ lam j ≠ 0)
    (hsum : ∑ j : Fin d with j.val < k, lam j = 0) :
    k = 2 ∧
      Nonempty (solvableOneDimDerived k hk1 hkd lam ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) := by
  obtain ⟨j₀, hj₀, hlam₀⟩ := hnonnil
  have hd0 : 0 < d := by omega
  have hd1 : 1 < d := by omega
  have hk2 : k = 2 := by
    by_contra hk_ne
    have hk_eq1 : k = 1 := by omega
    have hj0_val : j₀.val = 0 := by omega
    have hj_eq0 : j₀ = ⟨0, hd0⟩ := Fin.ext hj0_val
    have hfilt : (Finset.univ.filter fun j : Fin d ↦ j.val < k) = {⟨0, hd0⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, hk_eq1]; omega
    rw [hfilt, Finset.sum_singleton] at hsum
    exact hlam₀ (hj_eq0 ▸ hsum)
  have hfilt : (Finset.univ.filter fun j : Fin d ↦ j.val < k) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hk2]; omega
  rw [hfilt] at hsum
  have heq2 : ∑ j : Fin d, lam j = lam ⟨0, hd0⟩ + lam ⟨1, hd1⟩ := by
    refine (Equiv.sum_comp (finCongr hd2).symm lam).symm.trans ?_
    rw [Fin.sum_univ_two]; rfl
  rw [heq2] at hsum
  have h0_ne : lam ⟨0, hd0⟩ ≠ 0 := fun h0 ↦ by
    have h1 : lam ⟨1, hd1⟩ = 0 := by linear_combination hsum - h0
    have hj_cases : j₀.val = 0 ∨ j₀.val = 1 := by have := j₀.isLt; omega
    rcases hj_cases with hj0 | hj1
    · have hj_eq : j₀ = ⟨0, hd0⟩ := Fin.ext hj0
      rw [hj_eq] at hlam₀; exact hlam₀ h0
    · have hj_eq : j₀ = ⟨1, hd1⟩ := Fin.ext hj1
      rw [hj_eq] at hlam₀; exact hlam₀ h1
  have h1_eq : lam ⟨1, hd1⟩ = -lam ⟨0, hd0⟩ := by linear_combination hsum
  let b₀ := stdBasis (solvableOneDimDerivedMatrix k hk1 hkd lam)
  let b : Module.Basis (Fin 2) K (solvableOneDimDerived k hk1 hkd lam) :=
    (b₀.reindex (finCongr hd2)).unitsSMul
      fun _ ↦ Units.mk0 (lam ⟨0, hd0⟩)⁻¹ (inv_ne_zero h0_ne)
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, smul_mul_assoc,
      mul_smul_comm]
    rw [isNaturalBasis_stdBasis _ _ _ fun h ↦ hij ((finCongr hd2).symm.injective h),
      smul_zero, smul_zero]
  have h01_ne : (⟨0, hd0⟩ : Fin d) ≠ ⟨1, hd1⟩ := by simp [Fin.ext_iff]
  have hmat : structureMatrix b = maxIndexTwoDimMatrix K := by
    ext i j
    rw [structureMatrix_apply]
    have hsq : ∀ l : Fin 2,
        b l * b l = (if l = 0 then (1 : K) else -1) • (b 0 + b 1) := fun l ↦ by
      have hl_eq : b l = (lam ⟨0, hd0⟩)⁻¹ • b₀ ⟨l.val, by omega⟩ := by
        simp [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]; rfl
      have h0_eq : b 0 = (lam ⟨0, hd0⟩)⁻¹ • b₀ ⟨0, hd0⟩ := by
        simp [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]; rfl
      have h1_eq' : b 1 = (lam ⟨0, hd0⟩)⁻¹ • b₀ ⟨1, hd1⟩ := by
        simp [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]; rfl
      have hb₀_sq : b₀ ⟨l.val, by omega⟩ * b₀ ⟨l.val, by omega⟩ =
          lam ⟨l.val, by omega⟩ • (b₀ ⟨0, hd0⟩ + b₀ ⟨1, hd1⟩) := by
        apply ofMatrix_ext; intro t
        rw [stdBasis_mul_self, solvableOneDimDerivedMatrix_apply]
        have ht_lt : t.val < k := by rw [hk2]; have := t.isLt; omega
        simp only [ht_lt, ↓reduceIte, ofMatrix_smul_apply, ofMatrix_add_apply, b₀, stdBasis_apply]
        have ht_cases : t = ⟨0, hd0⟩ ∨ t = ⟨1, hd1⟩ := by
          rcases (by have := t.isLt; omega : t.val = 0 ∨ t.val = 1) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases ht_cases with ht0 | ht1 <;> [simp [ht0, h01_ne]; simp [ht1, h01_ne.symm]]
      rw [hl_eq, smul_mul_assoc, mul_smul_comm, hb₀_sq, smul_smul, h0_eq, h1_eq', ← smul_add]
      rcases (by fin_cases l <;> [left; right] <;> rfl : l = 0 ∨ l = 1) with rfl | rfl
      · simp only [smul_smul, ↓reduceIte]
        congr 1
        rw [show (⟨(0 : Fin 2).val, by omega⟩ : Fin d) = ⟨0, hd0⟩ from Fin.ext rfl]
        field_simp [h0_ne]
      · simp only [smul_smul]
        congr 1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          show (⟨(1 : Fin 2).val, by omega⟩ : Fin d) = ⟨1, hd1⟩ from
            Fin.ext (by simp),
          h1_eq]
        field_simp [h0_ne]
    rw [hsq i, map_smul, map_add, b.repr_self, b.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, smul_eq_mul, maxIndexTwoDimMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  let iso_mat : OfMatrix (structureMatrix b) ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K) :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      map_mul' := fun x y ↦ ofMatrix_ext fun l ↦ by
        let x' : OfMatrix (maxIndexTwoDimMatrix K) := x
        let y' : OfMatrix (maxIndexTwoDimMatrix K) := y
        change (x * y) l = (x' * y') l
        rw [ofMatrix_mul_apply, ofMatrix_mul_apply, hmat] }
  exact ⟨hk2, ⟨(equivOfMatrix b hb).trans iso_mat⟩⟩

end BlockQuotient

end Papers.arxiv_2502_05619
end
