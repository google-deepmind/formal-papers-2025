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


public import Papers.arxiv_2502_05619.SolvableBlockQuotient
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modularity and Distributivity of Block-Triangular Solvable Evolution Algebras

Formalization of Theorem 6.3 of Ladra, Páez-Guillán, and Pérez-Rodríguez,
*On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`):

- **Theorem 6.3**: `inSolvableBlockFamily_modularity_tfae` — equivalence
  of distributivity, modularity / upper semimodularity, single 2-dimensional block
  `E₁ ≃ₙₐ E₂(1, -1)` with `E / E₁²` a nilpotent evolution algebra of maximum index of
  nilpotency, and maximum index of solvability over a quadratically closed field of characteristic
  `≠ 2`;
- **Theorem 6.3 normal form**: `inSolvableBlockFamily_normalForm_of_hasMaxSolvabilityIndex` and
  `inSolvableBlockFamily_normalForm_of_isModularLattice` — existence of the normal-form basis with
  structure matrix `[[[1,1],[-1,-1]], 0; C, L]` of rank `dim E - 1` and nonzero first subdiagonal
  in `L`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi => simp [Finset.sum_insert hi]

/-! ### 3. Modularity and distributivity in `F(E₁, …, Eᵣ)`
    (`Theorem 6.3`) -/

section Theorem63

private theorem exists_normalized_single_twoDim_block_basis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hblk_nonnil : ∀ s, ∃ j : Fin (d s), j.val < k s ∧ lam s j ≠ 0)
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam)
    (hr1 : r = 1) (hd0 : d ⟨0, by omega⟩ = 2) :
    ∃ (hm : 2 ≤ Module.finrank K A) (b : Module.Basis (Fin (Module.finrank K A)) K A)
      (C : Matrix (Fin (Module.finrank K A - 2)) (Fin 2) K)
      (L : Matrix (Fin (Module.finrank K A - 2)) (Fin (Module.finrank K A - 2)) K),
      IsNaturalBasis b ∧
      (∀ u v : Fin (Module.finrank K A - 2), u ≤ v → L u v = 0) ∧
      structureMatrix b =
        (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
          (0 : Matrix (Fin 2) (Fin (Module.finrank K A - 2)) K) C L).submatrix
          (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm := by
  obtain ⟨n, hm₀, b₀, C₀, L₀, hb₀, hL₀, hmat₀⟩ := hF
  have hn_eq : Module.finrank K A = n := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  subst hn_eq
  let n := Module.finrank K A
  let s₀ : Fin r := ⟨0, hr⟩
  have hsum_d : ∑ s : Fin r, d s = 2 := by
    have huniv : (Finset.univ : Finset (Fin r)) = {s₀} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, s₀]; omega
    rw [huniv, Finset.sum_singleton]; exact hd0
  have hm : 2 ≤ n := hsum_d ▸ hm₀
  obtain ⟨j₀, hj₀_lt, hlam₀⟩ := hblk_nonnil s₀
  have hsum0 := (hlam s₀).2
  have hex_j₁ : ∃ j₁ : Fin (d s₀), j₁.val < k s₀ ∧ j₁ ≠ j₀ ∧ lam s₀ j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hseq : ∑ j : Fin (d s₀) with j.val < k s₀, lam s₀ j = lam s₀ j₀ := by
      rw [Finset.sum_eq_single j₀]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hall j hj hne
      · intro hni; exfalso; apply hni; simp [hj₀_lt]
    rw [hseq] at hsum0; exact hlam₀ hsum0
  obtain ⟨j₁, hj₁_lt, hj₁_ne, _⟩ := hex_j₁
  have hk0_eq2 : k s₀ = 2 := by
    have hkd0 := hkd s₀
    have hd_s0 : d s₀ = 2 := hd0
    have : j₀.val ≠ j₁.val := fun h ↦ hj₁_ne (Fin.ext h).symm
    omega
  let d2 : Fin 2 → K := fun j ↦ lam s₀ ⟨j.val, by omega⟩
  have hd2_pos : ∃ j : Fin 2, j.val < 2 ∧ d2 j ≠ 0 :=
    ⟨⟨j₀.val, by omega⟩, by simp; omega, by simpa [d2] using hlam₀⟩
  have hd2_sum : ∑ j : Fin 2 with j.val < 2, d2 j = 0 := by
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
    rw [hfilt, Fin.sum_univ_two]
    have hfilt0 : (Finset.univ.filter fun j : Fin (d s₀) ↦ j.val < k s₀) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hk0_eq2]
      exact Nat.lt_of_lt_of_eq j.isLt hd0
    rw [hfilt0] at hsum0
    have heq2 : ∑ j : Fin (d s₀), lam s₀ j =
        lam s₀ ⟨0, by omega⟩ + lam s₀ ⟨1, by omega⟩ := by
      refine (Equiv.sum_comp (finCongr hd0).symm (lam s₀)).symm.trans ?_
      rw [Fin.sum_univ_two]; rfl
    rw [heq2] at hsum0; exact hsum0
  have hfilt2 : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  have hd2_0_ne : d2 0 ≠ 0 := fun h ↦ by
    have h1 : d2 1 = 0 := by
      have := hd2_sum; rw [hfilt2, Fin.sum_univ_two] at this; linear_combination this - h
    obtain ⟨j, _, hj⟩ := hd2_pos; fin_cases j <;> simp_all
  have hd2_1_eq : d2 1 = -d2 0 := by
    have := hd2_sum; rw [hfilt2, Fin.sum_univ_two] at this; linear_combination this
  let scale : Fin n → Kˣ := fun i ↦
    if i.val < 2 then Units.mk0 (d2 0)⁻¹ (inv_ne_zero hd2_0_ne) else 1
  let b : Module.Basis (Fin n) K A := b₀.unitsSMul scale
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, smul_mul_assoc, mul_smul_comm, hb₀ i j hij,
      smul_zero]
  have hb₀_sq : ∀ i : Fin n, b₀ i * b₀ i = ∑ j : Fin n, structureMatrix b₀ i j • b₀ j :=
    mul_self_eq_sum_structureMatrix b₀
  have hidx_map : ∀ a : Fin 2,
      blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨a.val, by omega⟩⟩)) =
        ⟨a.val, by omega⟩ := fun a ↦ by
    ext; rw [blockSplitEquiv_inl_val, finSigmaFinEquiv_apply]; simp [s₀]
  have hb_0_sq : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = b ⟨0, by omega⟩ + b ⟨1, by omega⟩ := by
    have h0_eq : b ⟨0, by omega⟩ = (d2 0)⁻¹ • b₀ ⟨0, by omega⟩ := by
      simp [b, Module.Basis.unitsSMul_apply, scale]
    have h1_eq : b ⟨1, by omega⟩ = (d2 0)⁻¹ • b₀ ⟨1, by omega⟩ := by
      simp [b, Module.Basis.unitsSMul_apply, scale]
    have hb₀0_sq : b₀ ⟨0, by omega⟩ * b₀ ⟨0, by omega⟩ =
        d2 0 • (b₀ ⟨0, by omega⟩ + b₀ ⟨1, by omega⟩) := by
      rw [hb₀_sq ⟨0, by omega⟩, ← Equiv.sum_comp (blockSplitEquiv hm₀), Fintype.sum_sum_type]
      have hright : (∑ v : Fin (n - ∑ s, d s),
          structureMatrix b₀ ⟨0, by omega⟩ (blockSplitEquiv hm₀ (Sum.inr v)) •
            b₀ (blockSplitEquiv hm₀ (Sum.inr v))) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have h0 : (⟨0, by omega⟩ : Fin n) =
            blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨0, by omega⟩⟩)) :=
          (hidx_map 0).symm
        rw [h0, hmat₀, solvableBlockLowerMatrix_inl_inr, zero_smul]
      rw [hright, add_zero, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma,
        Finset.sum_eq_single s₀]
      · have hsum2 : ∑ j : Fin (d s₀),
            structureMatrix b₀ ⟨0, by omega⟩
              (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩))) •
              b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩))) =
            ∑ a : Fin 2,
              structureMatrix b₀ ⟨0, by omega⟩
                (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨a.val, by omega⟩⟩))) •
                b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨a.val, by omega⟩⟩))) := by
          refine (Equiv.sum_comp (finCongr hd0).symm _).symm.trans ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rfl
        rw [hsum2, Fin.sum_univ_two]
        dsimp only [Fin.val_zero, Fin.val_one]
        have he0 : structureMatrix b₀ ⟨0, by omega⟩
            (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨0, by omega⟩⟩))) = d2 0 := by
          have h0 : (⟨0, by omega⟩ : Fin n) =
              blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨0, by omega⟩⟩)) :=
            (hidx_map 0).symm
          rw [h0, hmat₀, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
          simp [hk0_eq2, d2]
        have he1 : structureMatrix b₀ ⟨0, by omega⟩
            (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨1, by omega⟩⟩))) = d2 0 := by
          have h0 : (⟨0, by omega⟩ : Fin n) =
              blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨0, by omega⟩⟩)) :=
            (hidx_map 0).symm
          rw [h0, hmat₀, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
          simp [hk0_eq2, d2]
        have hm0 := hidx_map 0; have hm1 := hidx_map 1
        dsimp only [Fin.val_zero, Fin.val_one] at hm0 hm1
        rw [he0, he1, hm0, hm1, smul_add]
      · intro s _ hne; exfalso; apply hne; ext; omega
      · intro hni; exact (hni (Finset.mem_univ s₀)).elim
    rw [h0_eq, h1_eq, smul_mul_assoc, mul_smul_comm, hb₀0_sq, smul_smul, smul_smul, smul_add]
    congr 1
    · congr 1; field_simp [hd2_0_ne]
    · congr 1; field_simp [hd2_0_ne]
  have hb_1_sq : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ =
      -(b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
    have h0_eq : b ⟨0, by omega⟩ = (d2 0)⁻¹ • b₀ ⟨0, by omega⟩ := by
      simp [b, Module.Basis.unitsSMul_apply, scale]
    have h1_eq : b ⟨1, by omega⟩ = (d2 0)⁻¹ • b₀ ⟨1, by omega⟩ := by
      simp [b, Module.Basis.unitsSMul_apply, scale]
    have hb₀1_sq : b₀ ⟨1, by omega⟩ * b₀ ⟨1, by omega⟩ =
        d2 1 • (b₀ ⟨0, by omega⟩ + b₀ ⟨1, by omega⟩) := by
      rw [hb₀_sq ⟨1, by omega⟩, ← Equiv.sum_comp (blockSplitEquiv hm₀), Fintype.sum_sum_type]
      have hright : (∑ v : Fin (n - ∑ s, d s),
          structureMatrix b₀ ⟨1, by omega⟩ (blockSplitEquiv hm₀ (Sum.inr v)) •
            b₀ (blockSplitEquiv hm₀ (Sum.inr v))) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have h1 : (⟨1, by omega⟩ : Fin n) =
            blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨1, by omega⟩⟩)) :=
          (hidx_map 1).symm
        rw [h1, hmat₀, solvableBlockLowerMatrix_inl_inr, zero_smul]
      rw [hright, add_zero, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma,
        Finset.sum_eq_single s₀]
      · have hsum2 : ∑ j : Fin (d s₀),
            structureMatrix b₀ ⟨1, by omega⟩
              (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩))) •
              b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, j⟩))) =
            ∑ a : Fin 2,
              structureMatrix b₀ ⟨1, by omega⟩
                (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨a.val, by omega⟩⟩))) •
                b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨a.val, by omega⟩⟩))) := by
          refine (Equiv.sum_comp (finCongr hd0).symm _).symm.trans ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rfl
        rw [hsum2, Fin.sum_univ_two]
        dsimp only [Fin.val_zero, Fin.val_one]
        have he0 : structureMatrix b₀ ⟨1, by omega⟩
            (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨0, by omega⟩⟩))) = d2 1 := by
          have h1 : (⟨1, by omega⟩ : Fin n) =
              blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨1, by omega⟩⟩)) :=
            (hidx_map 1).symm
          rw [h1, hmat₀, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
          simp [hk0_eq2, d2]
        have he1 : structureMatrix b₀ ⟨1, by omega⟩
            (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨1, by omega⟩⟩))) = d2 1 := by
          have h1 : (⟨1, by omega⟩ : Fin n) =
              blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s₀, ⟨1, by omega⟩⟩)) :=
            (hidx_map 1).symm
          rw [h1, hmat₀, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
          simp [hk0_eq2, d2]
        have hm0 := hidx_map 0; have hm1 := hidx_map 1
        dsimp only [Fin.val_zero, Fin.val_one] at hm0 hm1
        rw [he0, he1, hm0, hm1, smul_add]
      · intro s _ hne; exfalso; apply hne; ext; omega
      · intro hni; exact (hni (Finset.mem_univ s₀)).elim
    rw [h0_eq, h1_eq, smul_mul_assoc, mul_smul_comm, hb₀1_sq, smul_smul, smul_smul, smul_add,
      neg_add, ← neg_smul, ← neg_smul]
    congr 1
    · congr 1; rw [hd2_1_eq]; field_simp [hd2_0_ne]
    · congr 1; rw [hd2_1_eq]; field_simp [hd2_0_ne]
  let C : Matrix (Fin (n - 2)) (Fin 2) K := fun u a ↦
    structureMatrix b (blockSplitEquiv hm (Sum.inr u)) (blockSplitEquiv hm (Sum.inl a))
  let L : Matrix (Fin (n - 2)) (Fin (n - 2)) K := fun u v ↦
    structureMatrix b (blockSplitEquiv hm (Sum.inr u)) (blockSplitEquiv hm (Sum.inr v))
  have hb_high_eq : ∀ u : Fin (n - 2),
      b (blockSplitEquiv hm (Sum.inr u)) = b₀ (blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩)) :=
    fun u ↦ by
      have h1 : (blockSplitEquiv hm (Sum.inr u)).val = 2 + u.val := blockSplitEquiv_inr_val hm u
      have h2 : (blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩)).val = 2 + u.val := by
        rw [blockSplitEquiv_inr_val hm₀]
        dsimp only
        rw [hsum_d]
      have hidx : blockSplitEquiv hm (Sum.inr u) =
          blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩) := Fin.ext (h1.trans h2.symm)
      rw [hidx]
      have hnot : ¬ ((blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩)).val < 2) := by omega
      have hs1 : scale (blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩)) = 1 := by
        dsimp only [scale]; exact dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      simp only [b, Module.Basis.unitsSMul_apply, hs1, one_smul]
  have hL_entry : ∀ u v : Fin (n - 2), L u v = L₀ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ := by
    intro u v
    dsimp [L]
    change b.repr (b (blockSplitEquiv hm (Sum.inr u)) * b (blockSplitEquiv hm (Sum.inr u)))
        (blockSplitEquiv hm (Sum.inr v)) = _
    rw [hb_high_eq u]
    have hsq := hb₀_sq (blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩))
    rw [hsq, map_sum, finsupp_finset_sum_apply, ← Equiv.sum_comp (blockSplitEquiv hm₀),
      Fintype.sum_sum_type]
    have hleft0 : (∑ i : Fin (∑ s, d s),
        b.repr (structureMatrix b₀ (blockSplitEquiv hm₀ (Sum.inr ⟨u.val, by omega⟩))
          (blockSplitEquiv hm₀ (Sum.inl i)) • b₀ (blockSplitEquiv hm₀ (Sum.inl i)))
          (blockSplitEquiv hm (Sum.inr v))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hidx_ne : blockSplitEquiv hm₀ (Sum.inl i) ≠ blockSplitEquiv hm (Sum.inr v) := by
        intro h
        have hval := congrArg Fin.val h
        rw [blockSplitEquiv_inl_val, blockSplitEquiv_inr_val] at hval
        have hi_lt : i.val < 2 := hsum_d ▸ i.isLt
        omega
      have hb₀_eq : b₀ (blockSplitEquiv hm₀ (Sum.inl i)) =
          ((scale (blockSplitEquiv hm₀ (Sum.inl i)) : K)⁻¹) •
            b (blockSplitEquiv hm₀ (Sum.inl i)) := by
        simp [b, Module.Basis.unitsSMul_apply, Units.smul_def, smul_smul]
      rw [hb₀_eq, map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_of_ne hidx_ne.symm, mul_zero, mul_zero]
    rw [hleft0, zero_add, Finset.sum_eq_single (⟨v.val, by omega⟩ : Fin (n - ∑ s, d s))]
    · rw [← hb_high_eq v, map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, mul_one, hmat₀, solvableBlockLowerMatrix_inr_inr]
    · intro w' _ hne
      have hidx_ne : blockSplitEquiv hm₀ (Sum.inr w') ≠ blockSplitEquiv hm (Sum.inr v) := by
        intro h; have hval := congrArg Fin.val h
        rw [blockSplitEquiv_inr_val, blockSplitEquiv_inr_val] at hval
        have hsum2 : ∑ s, d s = 2 := hsum_d
        exact hne (Fin.ext (by dsimp; omega))
      have hb₀_eq :
          b₀ (blockSplitEquiv hm₀ (Sum.inr w')) = b (blockSplitEquiv hm₀ (Sum.inr w')) := by
        have h2 : (blockSplitEquiv hm₀ (Sum.inr w')).val = ∑ s, d s + w'.val :=
          blockSplitEquiv_inr_val hm₀ w'
        have hsum2 : ∑ s, d s = 2 := hsum_d
        have hnot : ¬ ((blockSplitEquiv hm₀ (Sum.inr w')).val < 2) := by omega
        have hs1 : scale (blockSplitEquiv hm₀ (Sum.inr w')) = 1 := by
          dsimp only [scale]; exact dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
        simp only [b, Module.Basis.unitsSMul_apply, hs1, one_smul]
      rw [hb₀_eq, map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_of_ne hidx_ne.symm, mul_zero]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  refine ⟨hm, b, C, L, hb, ?_, ?_⟩
  · intro u v huv
    rw [hL_entry u v]
    exact hL₀ _ _ (Fin.le_def.mpr (by dsimp; exact Fin.le_def.mp huv))
  · ext i j
    obtain ⟨wi, rfl⟩ := (blockSplitEquiv hm).surjective i
    obtain ⟨wj, rfl⟩ := (blockSplitEquiv hm).surjective j
    rcases wi with a₁ | u <;> rcases wj with a₂ | v
    · simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
      have ha₁ : blockSplitEquiv hm (Sum.inl a₁) = ⟨a₁.val, by omega⟩ := by
        ext; rw [blockSplitEquiv_inl_val]
      have ha₂ : blockSplitEquiv hm (Sum.inl a₂) = ⟨a₂.val, by omega⟩ := by
        ext; rw [blockSplitEquiv_inl_val]
      rw [ha₁, ha₂]
      fin_cases a₁ <;> fin_cases a₂
      · simp [structureMatrix_apply, hb_0_sq, b.repr_self]
      · simp [structureMatrix_apply, hb_0_sq, b.repr_self]
      · simp [structureMatrix_apply, hb_1_sq, b.repr_self]
      · simp [structureMatrix_apply, hb_1_sq, b.repr_self]
    · simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have ha₁ : blockSplitEquiv hm (Sum.inl a₁) = ⟨a₁.val, by omega⟩ := by
        ext; rw [blockSplitEquiv_inl_val]
      have hv_ne0 : blockSplitEquiv hm (Sum.inr v) ≠ ⟨0, by omega⟩ := by
        intro h; have hval := congrArg Fin.val h; rw [blockSplitEquiv_inr_val] at hval
        dsimp at hval; omega
      have hv_ne1 : blockSplitEquiv hm (Sum.inr v) ≠ ⟨1, by omega⟩ := by
        intro h; have hval := congrArg Fin.val h; rw [blockSplitEquiv_inr_val] at hval
        dsimp at hval; omega
      rw [ha₁]
      fin_cases a₁
      · simp [structureMatrix_apply, hb_0_sq, b.repr_self, hv_ne0.symm, hv_ne1.symm]
      · simp [structureMatrix_apply, hb_1_sq, b.repr_self, hv_ne0.symm, hv_ne1.symm]
    · simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁]
      rfl
    · simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
      rfl

private theorem not_isModularLattice_of_twoDim_block_square_in_span {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) (hquad : ∀ a : K, ∃ b : K, b ^ 2 = a)
    {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A)
    (hb0 : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = b ⟨0, by omega⟩ + b ⟨1, by omega⟩)
    (hb1 : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(b ⟨0, by omega⟩ + b ⟨1, by omega⟩))
    {z : A} (hz_ne : z ≠ 0) (hz0 : b.repr z ⟨0, by omega⟩ = 0)
    (hz1 : b.repr z ⟨1, by omega⟩ = 0)
    {γ : K} (hz_sq : z * z = γ • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩)) :
    ¬ IsModularLattice (NonUnitalSubalgebra K A) := by
  intro hmod
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let e₀ := b ⟨0, by omega⟩
  let e₁ := b ⟨1, by omega⟩
  have he01 : e₀ * e₁ = 0 := hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
  have he10 : e₁ * e₀ = 0 := hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
  have he0_z : e₀ * z = 0 := by
    rw [hb.comm, hb.mul_basis_eq_smul_mul_self z ⟨0, by omega⟩, hz0, zero_smul]
  have hz_e0 : z * e₀ = 0 := by rw [hb.comm, he0_z]
  have he1_z : e₁ * z = 0 := by
    rw [hb.comm, hb.mul_basis_eq_smul_mul_self z ⟨1, by omega⟩, hz1, zero_smul]
  have hz_e1 : z * e₁ = 0 := by rw [hb.comm, he1_z]
  let u := e₀ - e₁
  have hu_sq : u * u = 0 := by
    dsimp [u]; rw [sub_mul, mul_sub, mul_sub, hb0, hb1, he01, he10]; abel
  have hqi : ∀ W : NonUnitalSubalgebra K A, IsQuasiIdeal K W :=
    ((isModularLattice_subalgebra_tfae K A hsolv).out 1 3).mp hmod
  have hnot_qi : ∀ v : A, v * v = 0 → (∀ α β : K, α • u + β • v ≠ u * v) → False := by
    intro v hv hno
    let U := oneDimSubalgebra (K := K) u hu_sq
    let V := oneDimSubalgebra (K := K) v hv
    have hu_U : u ∈ U := by
      change u ∈ U.toSubmodule; rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    have hv_V : v ∈ V := by
      change v ∈ V.toSubmodule; rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    have hmul_in : u * v ∈ (U ⊔ V).toSubmodule :=
      (U ⊔ V).mul_mem (NonUnitalAlgebra.mem_sup_left hu_U) (NonUnitalAlgebra.mem_sup_right hv_V)
    rw [hqi U V, toSubmodule_oneDimSubalgebra, toSubmodule_oneDimSubalgebra,
      Submodule.mem_sup] at hmul_in
    obtain ⟨_, hx, _, hy, hxy⟩ := hmul_in
    rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨β, rfl⟩
    exact hno α β hxy
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, b.repr z i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hz_ne (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  have hi₀_0 : (⟨0, by omega⟩ : Fin n) ≠ i₀ := fun h ↦ hi₀ (h ▸ hz0)
  have hi₀_1 : (⟨1, by omega⟩ : Fin n) ≠ i₀ := fun h ↦ hi₀ (h ▸ hz1)
  by_cases hγ0 : γ = 0
  · let v := e₀ + e₁ + z
    have hv_sq : v * v = 0 := by
      dsimp [v]
      simp only [add_mul, mul_add, he0_z, he1_z, hz_e0, hz_e1, hz_sq, hγ0, zero_smul, he01, he10]
      rw [hb0, hb1]
      abel
    have huv : u * v = (2 : K) • (e₀ + e₁) := by
      dsimp [u, v]
      rw [sub_mul, mul_add, mul_add, mul_add, mul_add, he0_z, he1_z, hb0, hb1, he01, he10,
        two_smul]
      abel
    refine hnot_qi v hv_sq fun α β heq ↦ ?_
    rw [huv] at heq
    have hcz := congrArg (fun x ↦ b.repr x i₀) heq
    simp only [u, v, e₀, e₁, map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hi₀_0,
      Finsupp.single_eq_of_ne' hi₀_1, smul_eq_mul, mul_zero, sub_self, add_zero, zero_add] at hcz
    have hβ0 : β = 0 := (mul_eq_zero.mp hcz).resolve_right hi₀
    rw [hβ0, zero_smul, add_zero] at heq
    have hc0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) heq
    have hc1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) heq
    simp only [u, e₀, e₁, map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
      Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
      smul_eq_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hc0 hc1
    have h4 : (2 : K) * 2 = 0 := by linear_combination -hc0 - hc1
    exact mul_ne_zero h2ne h2ne h4
  · obtain ⟨α₀, hα₀⟩ := hquad (-γ⁻¹)
    have hα₀_ne : α₀ ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hα₀
      exact neg_ne_zero.mpr (inv_ne_zero hγ0) hα₀.symm
    let v := e₀ + α₀ • z
    have hv_sq : v * v = 0 := by
      dsimp [v]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul, hb0, he0_z, hz_e0, hz_sq, smul_smul, ← sq, hα₀]
      have hcoeff : (-γ⁻¹) * γ = -1 := by field_simp [hγ0]
      rw [hcoeff]; module
    have huv : u * v = e₀ + e₁ := by
      dsimp [u, v]
      rw [sub_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, he0_z, he1_z, hb0, he10]
      module
    refine hnot_qi v hv_sq fun α β heq ↦ ?_
    rw [huv] at heq
    have hcz := congrArg (fun x ↦ b.repr x i₀) heq
    simp only [u, v, e₀, e₁, map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hi₀_0,
      Finsupp.single_eq_of_ne' hi₀_1, smul_eq_mul, mul_zero, sub_self, zero_add, add_zero] at hcz
    have hβ0 : β = 0 := (mul_eq_zero.mp hcz).resolve_right (mul_ne_zero hα₀_ne hi₀)
    rw [hβ0, zero_smul, add_zero] at heq
    have hc0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) heq
    have hc1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) heq
    simp only [u, e₀, e₁, map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
      Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
      smul_eq_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hc0 hc1
    apply h2ne; linear_combination -hc0 - hc1

private theorem inSolvableBlockFamily_normalForm_of_codim
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hblk_nonnil : ∀ s, ∃ j : Fin (d s), j.val < k s ∧ lam s j ≠ 0)
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam)
    (hcodim_eq : Module.finrank K (squareSubmodule K A) = Module.finrank K A - 1) :
    ∃ (hm : 2 ≤ Module.finrank K A) (b : Module.Basis (Fin (Module.finrank K A)) K A)
      (C : Matrix (Fin (Module.finrank K A - 2)) (Fin 2) K)
      (L : Matrix (Fin (Module.finrank K A - 2)) (Fin (Module.finrank K A - 2)) K),
      IsNaturalBasis b ∧
      (∀ u v : Fin (Module.finrank K A - 2), u ≤ v → L u v = 0) ∧
      (∀ i : Fin (Module.finrank K A - 3),
        L ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≠ 0) ∧
      structureMatrix b =
        (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
          (0 : Matrix (Fin 2) (Fin (Module.finrank K A - 2)) K) C L).submatrix
          (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm ∧
      (structureMatrix b).rank = Module.finrank K A - 1 := by
  obtain ⟨hr1, hd0⟩ := inSolvableBlockFamily_hr1_hd0_of_codim hblk_nonnil hF hcodim_eq
  let n := Module.finrank K A
  obtain ⟨hm, b, C, L, hb, hL_tri, hmat⟩ :=
    exists_normalized_single_twoDim_block_basis hblk_nonnil hF hr1 hd0
  have hrk : (structureMatrix b).rank = n - 1 :=
    (rank_structureMatrix_eq_finrank_squareSubmodule_block b hb).trans hcodim_eq
  refine ⟨hm, b, C, L, hb, hL_tri, ?_, hmat, hrk⟩
  intro i hzero
  let k_sub := i.val + 2
  let W : Submodule K A := Submodule.span K {x : A | ∃ j : Fin n, j.val < k_sub ∧ x = b j}
  have hfinW : Module.finrank K W = k_sub := by
    let fW : Fin k_sub → A := fun j ↦ b ⟨j.val, by omega⟩
    have hfW_li : LinearIndependent K fW :=
      b.linearIndependent.comp (fun j : Fin k_sub ↦ (⟨j.val, by omega⟩ : Fin n))
        (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hfW_rng : Set.range fW = {x : A | ∃ j : Fin n, j.val < k_sub ∧ x = b j} := by
      ext x; simp only [Set.mem_range, fW, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, j.isLt, hj.symm⟩,
        fun ⟨j, hj, hx⟩ ↦ ⟨⟨j.val, hj⟩, hx.symm⟩⟩
    change Module.finrank K (Submodule.span K _) = k_sub
    rw [← hfW_rng, finrank_span_eq_card hfW_li, Fintype.card_fin]
  let g : Fin (k_sub + 1) → A := fun j ↦
    if hj : j.val = 0 then b ⟨0, by omega⟩ + b ⟨1, by omega⟩
    else b ⟨1 + j.val, by omega⟩ * b ⟨1 + j.val, by omega⟩
  have hg_in_W : ∀ j : Fin (k_sub + 1), g j ∈ W := by
    intro j
    by_cases hj0 : j.val = 0
    · simp only [g, hj0, ↓reduceDIte]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [k_sub], rfl⟩)
        (Submodule.subset_span ⟨⟨1, by omega⟩, by simp [k_sub], rfl⟩)
    · simp only [g, hj0, ↓reduceDIte]
      let u : Fin (n - 2) := ⟨j.val - 1, by omega⟩
      have hu_eq : (⟨1 + j.val, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inr u) := by
        ext; rw [blockSplitEquiv_inr_val]; dsimp [u]; omega
      rw [hu_eq, mul_self_eq_sum_structureMatrix b _,
        ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
        (Submodule.sum_mem _ fun v _ ↦ ?_)
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [k_sub], rfl⟩)
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨1, by omega⟩, by simp [k_sub], rfl⟩)
      · by_cases hv : v.val < i.val
        · exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨2 + v.val, by omega⟩, by dsimp [k_sub]; omega, rfl⟩)
        · by_cases hu_le_v : u ≤ v
          · rw [hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₂₂, hL_tri u v hu_le_v, zero_smul]
            exact Submodule.zero_mem _
          · have hu_val : u.val = i.val + 1 := by
              have h1 : v.val < u.val := lt_of_not_ge hu_le_v
              dsimp [u] at h1 ⊢; omega
            have hv_val : v.val = i.val := by
              have h1 : v.val < u.val := lt_of_not_ge hu_le_v
              dsimp [u] at h1; omega
            have hu_eq' : u = ⟨i.val + 1, by omega⟩ := Fin.ext hu_val
            have hv_eq' : v = ⟨i.val, by omega⟩ := Fin.ext hv_val
            rw [hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₂₂, hu_eq', hv_eq', hzero, zero_smul]
            exact Submodule.zero_mem _
  have hg_not_li : ¬ LinearIndependent K g := fun hli ↦ by
    have h1 := Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hg_in_W))
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfinW] at h1; omega
  rw [Fintype.linearIndependent_iff] at hg_not_li; push Not at hg_not_li
  obtain ⟨c, hc_sum, j_nz, hj_nz⟩ := hg_not_li
  let f : Fin (n - 1) → A := fun j ↦
    if hj : j.val = 0 then b ⟨0, by omega⟩ + b ⟨1, by omega⟩
    else b ⟨1 + j.val, by omega⟩ * b ⟨1 + j.val, by omega⟩
  have hb0_self : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ =
      b ⟨0, by omega⟩ + b ⟨1, by omega⟩ := by
    rw [mul_self_eq_sum_structureMatrix b ⟨0, by omega⟩,
      ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
    have h0 : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    have h1 : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    have hr0 : (∑ v : Fin (n - 2),
        structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inr v)) •
          b (blockSplitEquiv hm (Sum.inr v))) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [h0, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
    have h00 : structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inl 0)) = 1 := by
      rw [h0, hmat]; simp [maxIndexTwoDimMatrix_apply]
    have h01 : structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inl 1)) = 1 := by
      rw [h0, hmat]; simp [maxIndexTwoDimMatrix_apply]
    rw [hr0, add_zero, h00, h01, ← h0, ← h1, one_smul, one_smul]
  have hb1_self : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ =
      -(b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
    rw [mul_self_eq_sum_structureMatrix b ⟨1, by omega⟩,
      ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
    have h0 : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    have h1 : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    have hr0 : (∑ v : Fin (n - 2),
        structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inr v)) •
          b (blockSplitEquiv hm (Sum.inr v))) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [h1, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
    have h10 : structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inl 0)) = -1 := by
      rw [h1, hmat]; simp [maxIndexTwoDimMatrix_apply]
    have h11 : structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inl 1)) = -1 := by
      rw [h1, hmat]; simp [maxIndexTwoDimMatrix_apply]
    rw [hr0, add_zero, h10, h11, ← h0, ← h1, neg_one_smul, neg_one_smul, ← neg_add]
  have hsq_eq : squareSubmodule K A = Submodule.span K (Set.range f) := by
    rw [squareSubmodule_eq_span_mul_self b hb]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩
      dsimp only
      by_cases hl0 : l.val = 0
      · rw [show l = ⟨0, by omega⟩ from Fin.ext hl0, hb0_self]
        exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩
      · by_cases hl1 : l.val = 1
        · rw [show l = ⟨1, by omega⟩ from Fin.ext hl1, hb1_self]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩)
        · have hl_eq : b l * b l = f ⟨l.val - 1, by omega⟩ := by
            simp only [f, show l.val - 1 ≠ 0 by omega, ↓reduceDIte]
            have hl' : (⟨1 + (l.val - 1), by omega⟩ : Fin n) = l := Fin.ext (by dsimp; omega)
            rw [hl']
          rw [hl_eq]; exact Submodule.subset_span ⟨⟨l.val - 1, by omega⟩, rfl⟩
    · rintro _ ⟨l, rfl⟩
      by_cases hl0 : l.val = 0
      · simp only [f, hl0, ↓reduceDIte, ← hb0_self]
        exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      · simp only [f, hl0, ↓reduceDIte]
        exact Submodule.subset_span ⟨⟨1 + l.val, by omega⟩, rfl⟩
  have hf_li : LinearIndependent K f :=
    linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Fintype.card_fin, Set.finrank, ← hsq_eq, hcodim_eq])
  let c' : Fin (n - 1) → K := fun l ↦
    if hl : l.val < k_sub + 1 then c ⟨l.val, hl⟩ else 0
  have hc'_sum : ∑ l : Fin (n - 1), c' l • f l = 0 := by
    rw [← hc_sum, ← Finset.sum_subset (s₁ := Finset.univ.image
      (fun j : Fin (k_sub + 1) ↦ (⟨j.val, by omega⟩ : Fin (n - 1))))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c', j.isLt, ↓reduceDIte, f, g]
    · intro l _ hnl
      have hnot : ¬ (l.val < k_sub + 1) := fun hlt ↦
        hnl (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hc0 : c' l = 0 := dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
      rw [hc0, zero_smul]
  have hc'0 := Fintype.linearIndependent_iff.mp hf_li c' hc'_sum ⟨j_nz.val, by omega⟩
  simp only [c', j_nz.isLt, ↓reduceDIte] at hc'0
  exact hj_nz hc'0

/-- **Theorem 6.3**: over a quadratically closed field `K` of
characteristic different from `2`, for any solvable non-nilpotent evolution algebra `A` in the
block lower-triangular family `F(E₁, …, Eᵣ)` where every block `E_s` is non-nilpotent, the
following are equivalent:
(i) `NonUnitalSubalgebra K A` is distributive;
(ii) `NonUnitalSubalgebra K A` is modular (and upper semimodular);
(iii) `r = 1`, `E₁ ≃ₙₐ OfMatrix (maxIndexTwoDimMatrix K)` (`E₂(1, -1)`), and for every
  block-lower-triangular presentation, the quotient `A / E₁²` is a nilpotent evolution algebra with
  maximum index of nilpotency;
(iv) `A` has maximum index of solvability. -/
theorem inSolvableBlockFamily_modularity_tfae
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hchar : ringChar K ≠ 2) (hquad : ∀ a : K, ∃ b : K, b ^ 2 = a)
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hblk_nonnil : ∀ s, ∃ j : Fin (d s), j.val < k s ∧ lam s j ≠ 0)
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam)
    (_hnonnil : ¬ IsNilpotent K A) :
    List.TFAE [
      IsDistribLattice (NonUnitalSubalgebra K A),
      IsModularLattice (NonUnitalSubalgebra K A) ∧
        IsUpperModularLattice (NonUnitalSubalgebra K A),
      r = 1 ∧
        Nonempty (solvableOneDimDerived (k ⟨0, hr⟩) (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩)
          (lam ⟨0, hr⟩) ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) ∧
        ∀ (n : ℕ) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
          (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
          (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
          (hb : IsNaturalBasis b),
          (∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0) →
          ∀ (hmat : structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L),
          let hI := isTwoSidedIdealSubmodule_blockOneSquareSubmodule
            hr d k hk1 hkd lam hm b C L hb hmat
          IsEvolutionAlgebra K (IdealQuotient hI) ∧ IsNilpotent K (IdealQuotient hI) ∧
            HasMaxNilpotencyIndex K (IdealQuotient hI),
      HasMaxSolvabilityIndex K A
    ] := by
  obtain ⟨n₀, hm₀, b₀, C₀, L₀, hb₀, hL₀, hmat₀⟩ := hF
  have hfinA : FiniteDimensional K A := Module.Finite.of_basis b₀
  have hfin_eq : Module.finrank K A = n₀ := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  have hF' : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam :=
    ⟨n₀, hm₀, b₀, C₀, L₀, hb₀, hL₀, hmat₀⟩
  have hsolv : IsSolvable K A := hF'.isSolvable
  have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b₀ hb₀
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
  have hn_ge2 : 2 ≤ Module.finrank K A := by
    have h1 := hd_ge2 ⟨0, hr⟩
    have h2 : d ⟨0, hr⟩ ≤ ∑ s : Fin r, d s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  tfae_have 1 → 2 := fun hdist ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 4 := by
    rintro ⟨hmod, _⟩
    let EBlk := fun s : Fin r ↦ solvableOneDimDerived (k s) (hk1 s) (hkd s) (lam s)
    let emb : ((s : Fin r) → EBlk s) →ₙₐ[K] A :=
      { toFun := fun x ↦ ∑ s : Fin r, ∑ j : Fin (d s),
          x s j • b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))
        map_add' := fun x y ↦ by
          have hadd : ∀ (s : Fin r) (j : Fin (d s)), (x + y) s j = x s j + y s j := fun _ _ ↦ rfl
          simp_rw [hadd, add_smul, Finset.sum_add_distrib]
        map_zero' := by
          have hz : ∀ (s : Fin r) (j : Fin (d s)),
              (0 : (s : Fin r) → EBlk s) s j = 0 := fun _ _ ↦ rfl
          simp_rw [hz, zero_smul, Finset.sum_const_zero]
        map_smul' := fun c x ↦ by
          have hsm : ∀ (s : Fin r) (j : Fin (d s)), (c • x) s j = c * x s j := fun _ _ ↦ rfl
          simp_rw [hsm, mul_smul]
          change _ = c • ∑ s : Fin r, ∑ j : Fin (d s),
            x s j • b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))
          simp only [Finset.smul_sum]
        map_mul' := fun x y ↦ by
          have hlhs : ∀ (a b' : (s : Fin r) → EBlk s),
              (∑ s : Fin r, ∑ j : Fin (d s),
                a s j • b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))) *
              (∑ s : Fin r, ∑ j : Fin (d s),
                b' s j • b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))) =
              ∑ s : Fin r, ∑ j : Fin (d s),
                (a s j * b' s j) •
                  (b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) *
                    b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))) := by
            intro a b'
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single s]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_eq_single j]
              · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
              · intro l _ hlj
                rw [smul_mul_assoc, mul_smul_comm, hb₀ _ _ (fun h ↦ by
                  have hsig := finSigmaFinEquiv.injective
                    (Sum.inl.inj ((blockSplitEquiv hm₀).injective h))
                  exact hlj.symm (eq_of_heq (Sigma.mk.inj hsig).2)), smul_zero, smul_zero]
              · intro hni; exact (hni (Finset.mem_univ j)).elim
            · intro s' _ hs'
              rw [Finset.sum_mul]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              rw [smul_mul_assoc, mul_smul_comm, hb₀ _ _ (fun h ↦ by
                have hsig := finSigmaFinEquiv.injective
                  (Sum.inl.inj ((blockSplitEquiv hm₀).injective h))
                exact hs'.symm (congrArg Sigma.fst hsig)), smul_zero, smul_zero]
            · intro hni; exact (hni (Finset.mem_univ s)).elim
          rw [hlhs]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsq_s : ∀ j : Fin (d s),
              b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) *
                b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) =
              lam s j • ∑ l : Fin (d s),
                (if l.val < k s then (1 : K) else 0) •
                  b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, l⟩))) := by
            intro j
            rw [mul_self_eq_sum_structureMatrix b₀ _,
              ← Equiv.sum_comp (blockSplitEquiv hm₀), Fintype.sum_sum_type]
            have hr0 : (∑ v : Fin (n₀ - ∑ s', d s'),
                structureMatrix b₀ (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))
                  (blockSplitEquiv hm₀ (Sum.inr v)) •
                  b₀ (blockSplitEquiv hm₀ (Sum.inr v))) = 0 :=
              Finset.sum_eq_zero fun v _ ↦ by
                rw [hmat₀, solvableBlockLowerMatrix_inl_inr, zero_smul]
            rw [hr0, add_zero, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma,
              Finset.sum_eq_single s]
            · rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [hmat₀, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
              simp only [↓reduceIte, smul_smul]; congr 1
              by_cases hl : l.val < k s <;> simp [hl]
            · intro s' _ hs'
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              rw [hmat₀, solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
              simp [Ne.symm hs']
            · intro hni; exact (hni (Finset.mem_univ s)).elim
          simp_rw [hsq_s, smul_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_smul]; congr 1
          rw [Pi.mul_apply, ofMatrix_mul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [solvableOneDimDerivedMatrix_apply]
          by_cases hl : l.val < k s
          · simp only [hl, ↓reduceIte]; ring
          · simp only [hl, ↓reduceIte, mul_zero, zero_mul] }
    have hcoord_eval : ∀ (z : (s : Fin r) → EBlk s) (s : Fin r) (j : Fin (d s)),
        b₀.repr (emb z) (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩))) = z s j := by
      intro z s j
      dsimp [emb]
      rw [map_sum, finsupp_finset_sum_apply]
      refine (Finset.sum_eq_single s (fun s' _ hs' ↦ ?_)
        (fun hni ↦ (hni (Finset.mem_univ s)).elim)).trans ?_
      · rw [map_sum, finsupp_finset_sum_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s', l⟩)) ≠
            blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)) := fun h ↦ by
          have := finSigmaFinEquiv.injective (Sum.inl.inj ((blockSplitEquiv hm₀).injective h))
          exact hs' (congrArg Sigma.fst this)
        simp [map_smul, b₀.repr_self, Finsupp.single_eq_of_ne' hne]
      · rw [map_sum, finsupp_finset_sum_apply]
        refine (Finset.sum_eq_single j (fun l _ hlj ↦ ?_)
          (fun hni ↦ (hni (Finset.mem_univ j)).elim)).trans ?_
        · have hne : blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, l⟩)) ≠
              blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)) := fun h ↦ by
            have := finSigmaFinEquiv.injective (Sum.inl.inj ((blockSplitEquiv hm₀).injective h))
            exact hlj (eq_of_heq (Sigma.mk.inj this).2)
          simp [map_smul, b₀.repr_self, Finsupp.single_eq_of_ne' hne]
        · simp [map_smul, b₀.repr_self]
    have hemb_inj : Function.Injective emb := by
      intro x y hxy; funext s; apply ofMatrix_ext; intro j
      have hcoord := congrArg (fun z ↦
        b₀.repr z (blockSplitEquiv hm₀ (Sum.inl (finSigmaFinEquiv ⟨s, j⟩)))) hxy
      exact (hcoord_eval x s j).symm.trans (hcoord.trans (hcoord_eval y s j))
    have hmod_pi : IsModularLattice (NonUnitalSubalgebra K ((s : Fin r) → EBlk s)) := by
      have : IsModularLattice (NonUnitalSubalgebra K A) := hmod
      exact isModularLattice_subalgebra_of_nonUnitalAlgHom_injective emb hemb_inj
    have : ∀ s : Fin r, FiniteDimensional K (EBlk s) := fun s ↦
      Module.Finite.equiv (ofMatrixEquiv _).symm
    have hr1 : r = 1 := by
      by_contra hr_ne
      exact not_isModularLattice_pi_solvable_finrank_derivedSeries_one hchar (by omega) EBlk
        (fun s ↦ IsEvolutionAlgebra.of_basis (stdBasis _) (isNaturalBasis_stdBasis _))
        (fun s ↦ isSolvable_solvableOneDimDerived (k s) (hk1 s) (hkd s) (lam s) (hlam s).2)
        (fun s hnil ↦ by
          have hall :=
            (isNilpotent_solvableOneDimDerived_iff (k s) (hk1 s) (hkd s) (lam s)).mp hnil
          obtain ⟨j, hj, hne⟩ := hblk_nonnil s; exact hne (hall j hj))
        (fun s ↦ by
          rw [derivedSeries_one]
          exact finrank_squareSubmodule_solvableOneDimDerived
            (k s) (hk1 s) (hkd s) (lam s) (hlam s).1)
        hmod_pi
    let s₀ : Fin r := ⟨0, hr⟩
    have hd0 : d s₀ = 2 := by
      have hmod_s0 : IsModularLattice (NonUnitalSubalgebra K (EBlk s₀)) := by
        have : IsModularLattice (NonUnitalSubalgebra K ((s : Fin r) → EBlk s)) := hmod_pi
        exact isModularLattice_subalgebra_of_nonUnitalAlgHom_injective
          { toFun := Pi.single s₀
            map_add' := Pi.single_add s₀
            map_mul' := fun x y ↦ by
              ext t; rw [Pi.mul_apply]
              by_cases ht : t = s₀
              · subst ht; rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
              · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, zero_mul]
            map_zero' := Pi.single_zero s₀
            map_smul' := fun c x ↦ Pi.single_smul s₀ c x }
          (fun _ _ h ↦ Pi.single_injective s₀ h)
      have : FiniteDimensional K (EBlk s₀) := Module.Finite.equiv (ofMatrixEquiv _).symm
      have hdim_pair : Module.finrank K (EBlk s₀) = 2 ∧
          Nonempty (EBlk s₀ ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) :=
        ((solvable_finrank_derivedSeries_one_modularity_tfae hchar
          (by rw [Module.finrank_eq_card_basis (stdBasis _), Fintype.card_fin]; exact hd_ge2 s₀)
          (IsEvolutionAlgebra.of_basis (stdBasis _) (isNaturalBasis_stdBasis _))
          (isSolvable_solvableOneDimDerived _ (hk1 s₀) (hkd s₀) (lam s₀) (hlam s₀).2)
          (fun hnil ↦ by
            have hall :=
              (isNilpotent_solvableOneDimDerived_iff _ (hk1 s₀) (hkd s₀) (lam s₀)).mp hnil
            obtain ⟨j, hj, hne⟩ := hblk_nonnil s₀; exact hne (hall j hj))
          (by rw [derivedSeries_one]
              exact finrank_squareSubmodule_solvableOneDimDerived
                _ (hk1 s₀) (hkd s₀) (lam s₀) (hlam s₀).1)).out 2 3).mp hmod_s0
      have hdim0 : Module.finrank K (EBlk s₀) = 2 := hdim_pair.1
      rwa [Module.finrank_eq_card_basis (stdBasis _), Fintype.card_fin] at hdim0
    obtain ⟨hm, b, C, L, hb, hL_tri, hmat⟩ :=
      exists_normalized_single_twoDim_block_basis hblk_nonnil hF' hr1 hd0
    let n := Module.finrank K A
    have hb0 : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = b ⟨0, by omega⟩ + b ⟨1, by omega⟩ := by
      rw [mul_self_eq_sum_structureMatrix b ⟨0, by omega⟩,
        ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
      have h0 : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
        ext; rw [blockSplitEquiv_inl_val]; rfl
      have h1 : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
        ext; rw [blockSplitEquiv_inl_val]; rfl
      have hr0 : (∑ v : Fin (n - 2),
          structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inr v)) •
            b (blockSplitEquiv hm (Sum.inr v))) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          rw [h0, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
      have h00 : structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inl 0)) = 1 := by
        rw [h0, hmat]; simp [maxIndexTwoDimMatrix_apply]
      have h01 : structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inl 1)) = 1 := by
        rw [h0, hmat]; simp [maxIndexTwoDimMatrix_apply]
      rw [hr0, add_zero, h00, h01, ← h0, ← h1, one_smul, one_smul]
    have hb1 : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
      rw [mul_self_eq_sum_structureMatrix b ⟨1, by omega⟩,
        ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
      have h0 : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
        ext; rw [blockSplitEquiv_inl_val]; rfl
      have h1 : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
        ext; rw [blockSplitEquiv_inl_val]; rfl
      have hr0 : (∑ v : Fin (n - 2),
          structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inr v)) •
            b (blockSplitEquiv hm (Sum.inr v))) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          rw [h1, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
      have h10 : structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inl 0)) = -1 := by
        rw [h1, hmat]; simp [maxIndexTwoDimMatrix_apply]
      have h11 : structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inl 1)) = -1 := by
        rw [h1, hmat]; simp [maxIndexTwoDimMatrix_apply]
      rw [hr0, add_zero, h10, h11, ← h0, ← h1, neg_one_smul, neg_one_smul, ← neg_add]
    let f : Fin (n - 1) → A := fun j ↦
      if hj : j.val = 0 then b ⟨0, by omega⟩ + b ⟨1, by omega⟩
      else b ⟨1 + j.val, by omega⟩ * b ⟨1 + j.val, by omega⟩
    have hsq_eq : squareSubmodule K A = Submodule.span K (Set.range f) := by
      rw [squareSubmodule_eq_span_mul_self b hb]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hb0]
          exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩
        · by_cases hi1 : i.val = 1
          · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hb1]
            exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩)
          · have hi_eq : b i * b i = f ⟨i.val - 1, by omega⟩ := by
              simp only [f, show i.val - 1 ≠ 0 by omega, ↓reduceDIte]
              have hi' : (⟨1 + (i.val - 1), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
              rw [hi']
            rw [hi_eq]; exact Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, rfl⟩
      · rintro _ ⟨j, rfl⟩
        by_cases hj0 : j.val = 0
        · simp only [f, hj0, ↓reduceDIte, ← hb0]
          exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
        · simp only [f, hj0, ↓reduceDIte]
          exact Submodule.subset_span ⟨⟨1 + j.val, by omega⟩, rfl⟩
    have hcodim : Module.finrank K (squareSubmodule K A) + 1 = n := by
      have hle : Module.finrank K (squareSubmodule K A) ≤ n - 1 := by
        have hle_f := finrank_range_le_card (R := K) f
        rw [Set.finrank, Fintype.card_fin] at hle_f
        rw [hsq_eq]; exact hle_f
      by_contra hne
      have hlt : Module.finrank K (squareSubmodule K A) < n - 1 := by omega
      have hnot_li : ¬ LinearIndependent K f := fun hli ↦ by
        have h1 := finrank_span_eq_card hli
        rw [Fintype.card_fin, ← hsq_eq] at h1; omega
      rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
      obtain ⟨c, hc_sum, j_nz, hj_nz⟩ := hnot_li
      have hex_u : ∃ u : Fin (n - 2), c ⟨u.val + 1, by omega⟩ ≠ 0 := by
        by_contra hall; push Not at hall
        have hc0_eq : c ⟨0, by omega⟩ • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) = 0 := by
          rw [← hc_sum, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [f]
          · intro j _ hj0
            have hj_pos : 1 ≤ j.val := by
              have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
            have h0 := hall ⟨j.val - 1, by omega⟩
            have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by simp; omega)
            rw [hj_eq] at h0; rw [h0, zero_smul]
          · intro hni; exact (hni (Finset.mem_univ _)).elim
        have hc00 : c ⟨0, by omega⟩ = 0 := by
          refine (smul_eq_zero.mp hc0_eq).resolve_right fun h0 ↦ ?_
          have h := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) h0
          simp [b.repr_self,
            Finsupp.single_eq_of_ne' (by intro h'; have := congrArg Fin.val h'; simp at this :
              (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)] at h
        by_cases hj0 : j_nz.val = 0
        · have hj_eq0 : j_nz = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq0] at hj_nz; exact hj_nz hc00
        · have h0 := hall ⟨j_nz.val - 1, by omega⟩
          have hj_eq : (⟨j_nz.val - 1 + 1, by omega⟩ : Fin (n - 1)) = j_nz :=
            Fin.ext (by simp; omega)
          rw [hj_eq] at h0; exact hj_nz h0
      choose α hα using fun u : Fin (n - 2) ↦ hquad (c ⟨u.val + 1, by omega⟩)
      let z : A := ∑ u : Fin (n - 2), α u • b ⟨2 + u.val, by omega⟩
      have hz_ne : z ≠ 0 := by
        obtain ⟨u₀, hu₀⟩ := hex_u
        intro h0
        have hc := congrArg (fun x ↦ b.repr x ⟨2 + u₀.val, by omega⟩) h0
        rw [map_sum, map_zero, Finsupp.zero_apply, finsupp_finset_sum_apply,
          Finset.sum_eq_single u₀] at hc
        · simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one] at hc
          apply hu₀; rw [← hα u₀, hc, zero_pow (by omega)]
        · intro u _ hne
          have hidx_ne : (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨2 + u₀.val, by omega⟩ := by
            intro h; apply hne; ext; have := congrArg Fin.val h; simp at this; omega
          simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hidx_ne]
        · intro hni; exact (hni (Finset.mem_univ u₀)).elim
      have hz0 : b.repr z ⟨0, by omega⟩ = 0 := by
        rw [map_sum, finsupp_finset_sum_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_
        simp [map_smul, b.repr_self,
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)]
      have hz1 : b.repr z ⟨1, by omega⟩ = 0 := by
        rw [map_sum, finsupp_finset_sum_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_
        simp [map_smul, b.repr_self,
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)]
      have hz_sq : z * z = (-c ⟨0, by omega⟩) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
        have hmul_z : z * z = ∑ u : Fin (n - 2),
            c ⟨u.val + 1, by omega⟩ •
              (b ⟨2 + u.val, by omega⟩ * b ⟨2 + u.val, by omega⟩) := by
          dsimp [z]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single u]
          · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hα u]
          · intro v _ hvu
            have hne : (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨2 + v.val, by omega⟩ := by
              intro h; apply hvu; ext; have := congrArg Fin.val h; simp at this; omega
            rw [smul_mul_assoc, mul_smul_comm, hb _ _ hne, smul_zero, smul_zero]
          · intro hni; exact (hni (Finset.mem_univ u)).elim
        rw [hmul_z]
        have hsplit : ∑ j : Fin (n - 1), c j • f j =
            c ⟨0, by omega⟩ • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) +
            ∑ u : Fin (n - 2), c ⟨u.val + 1, by omega⟩ •
              (b ⟨2 + u.val, by omega⟩ * b ⟨2 + u.val, by omega⟩) := by
          let e_sp : Fin 1 ⊕ Fin (n - 2) ≃ Fin (n - 1) :=
            (Equiv.sumCongr (Equiv.refl (Fin 1))
              (finCongr (by omega : n - 2 = (n - 1) - 1))).trans
              (blockSplitEquiv (show 1 ≤ n - 1 by omega))
          rw [← Equiv.sum_comp e_sp, Fintype.sum_sum_type, Fin.sum_univ_one]
          have h0_eq : e_sp (Sum.inl 0) = ⟨0, by omega⟩ := by
            ext; simp [e_sp, blockSplitEquiv_inl_val]
          rw [h0_eq]; simp only [f, ↓reduceDIte]; congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hu_eq : e_sp (Sum.inr u) = ⟨u.val + 1, by omega⟩ := by
            ext; simp [e_sp, blockSplitEquiv_inr_val]; omega
          rw [hu_eq]
          simp only [show u.val + 1 ≠ 0 by omega, ↓reduceDIte]
          have hb_eq : b ⟨1 + (u.val + 1), by omega⟩ = b ⟨2 + u.val, by omega⟩ :=
            congrArg b (Fin.ext (by dsimp; omega))
          rw [hb_eq]
        rw [hsplit] at hc_sum
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc_sum
      have : FiniteDimensional K A := hfinA
      exact not_isModularLattice_of_twoDim_block_square_in_span
        hchar hquad hm b hb hsolv hb0 hb1 hz_ne hz0 hz1 hz_sq hmod
    have : FiniteDimensional K A := hfinA
    exact (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv (by omega)).mpr hcodim
  have h34 :
      (r = 1 ∧
        Nonempty (solvableOneDimDerived (k ⟨0, hr⟩) (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩)
          (lam ⟨0, hr⟩) ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) ∧
        ∀ (n : ℕ) (hm : ∑ s, d s ≤ n) (b : Module.Basis (Fin n) K A)
          (C : Matrix (Fin (n - ∑ s, d s)) (Fin (∑ s, d s)) K)
          (L : Matrix (Fin (n - ∑ s, d s)) (Fin (n - ∑ s, d s)) K)
          (hb : IsNaturalBasis b),
          (∀ u v : Fin (n - ∑ s, d s), u ≤ v → L u v = 0) →
          ∀ (hmat : structureMatrix b = solvableBlockLowerMatrix d k hk1 hkd lam hm C L),
          let hI := isTwoSidedIdealSubmodule_blockOneSquareSubmodule
            hr d k hk1 hkd lam hm b C L hb hmat
          IsEvolutionAlgebra K (IdealQuotient hI) ∧ IsNilpotent K (IdealQuotient hI) ∧
            HasMaxNilpotencyIndex K (IdealQuotient hI)) →
      HasMaxSolvabilityIndex K A := by
    rintro ⟨hr1, ⟨e1⟩, hquot⟩
    have hd0 : d ⟨0, hr⟩ = 2 := by
      let e1_lin : _ ≃ₗ[K] _ :=
        { toFun := e1
          invFun := e1.symm
          left_inv := e1.left_inv
          right_inv := e1.right_inv
          map_add' := map_add e1
          map_smul' := map_smul e1 }
      have hdim_e := LinearEquiv.finrank_eq e1_lin
      have h1 : Module.finrank K
          (solvableOneDimDerived (k ⟨0, hr⟩) (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩) (lam ⟨0, hr⟩)) =
          d ⟨0, hr⟩ := by
        rw [Module.finrank_eq_card_basis (stdBasis _), Fintype.card_fin]
      have h2 : Module.finrank K (OfMatrix (maxIndexTwoDimMatrix K)) = 2 := by
        rw [Module.finrank_eq_card_basis (stdBasis _), Fintype.card_fin]
      omega
    obtain ⟨hEvoQ, hnilQ, hmaxNilQ⟩ := hquot n₀ hm₀ b₀ C₀ L₀ hb₀ hL₀ hmat₀
    let hI₀ := isTwoSidedIdealSubmodule_blockOneSquareSubmodule
      hr d k hk1 hkd lam hm₀ b₀ C₀ L₀ hb₀ hmat₀
    have : FiniteDimensional K A := hfinA
    have : FiniteDimensional K (IdealQuotient hI₀) :=
      Module.Finite.of_surjective (idealQuotientMk hI₀ : A →ₗ[K] IdealQuotient hI₀)
        (idealQuotientMk_surjective hI₀)
    have hdim_Q : Module.finrank K (IdealQuotient hI₀) + 1 = Module.finrank K A := by
      have hq := Submodule.finrank_quotient_add_finrank
        (blockOneSquareSubmodule hr d k hm₀ b₀)
      change Module.finrank K (IdealQuotient hI₀) +
        Module.finrank K ↥(blockOneSquareSubmodule hr d k hm₀ b₀) = Module.finrank K A at hq
      rw [finrank_blockOneSquareSubmodule hr d k (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩) hm₀ b₀] at hq
      exact hq
    have hsolvQ : IsSolvable K (IdealQuotient hI₀) := isSolvable_of_isNilpotent_blockQuot hnilQ
    have hmaxSolvQ : HasMaxSolvabilityIndex K (IdealQuotient hI₀) :=
      (hasMaxNilpotencyIndex_iff_hasMaxSolvabilityIndex_of_isNilpotent
        (by omega) hEvoQ hnilQ).mp hmaxNilQ
    have hcodim_Q :
        Module.finrank K (squareSubmodule K (IdealQuotient hI₀)) + 1 =
          Module.finrank K (IdealQuotient hI₀) :=
      (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvoQ hsolvQ (by omega)).mp hmaxSolvQ
    have hI₀_le : blockOneSquareSubmodule hr d k hm₀ b₀ ≤ squareSubmodule K A :=
      blockOneSquareSubmodule_le_squareSubmodule hr d k hk1 hkd lam hm₀ b₀ C₀ L₀ hmat₀
        (hlam ⟨0, hr⟩).1
    have hsq_drop := finrank_squareSubmodule_idealQuotient_eq hr d k
      (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩) hm₀ b₀ hI₀ hI₀_le
    exact (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv (by omega)).mpr
      (by omega)
  tfae_have 4 → 3 := by
    intro hmax
    have : FiniteDimensional K A := hfinA
    have hcodim_eq : Module.finrank K (squareSubmodule K A) = Module.finrank K A - 1 := by
      have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv (by omega)).mp hmax
      omega
    obtain ⟨hr1, hd0⟩ := inSolvableBlockFamily_hr1_hd0_of_codim hblk_nonnil hF' hcodim_eq
    obtain ⟨hk0, ⟨e1⟩⟩ := solvableOneDimDerived_equiv_maxIndexTwoDim_of_twoDim
      (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩) (lam ⟨0, hr⟩) hd0 (hblk_nonnil ⟨0, hr⟩) (hlam ⟨0, hr⟩).2
    refine ⟨hr1, ⟨e1⟩, fun n hm b C L hb hL hmat ↦ ?_⟩
    let hI := isTwoSidedIdealSubmodule_blockOneSquareSubmodule hr d k hk1 hkd lam hm b C L hb hmat
    obtain ⟨hEvoQ, hnilQ⟩ := isNilpotent_idealQuotient_blockOneSquare
      hr d k hk1 hkd lam hm b C L hb hr1 hd0 hk0 hL hmat hI
    have hn_eq : n = Module.finrank K A := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have : FiniteDimensional K (IdealQuotient hI) :=
      Module.Finite.of_surjective (idealQuotientMk hI : A →ₗ[K] IdealQuotient hI)
        (idealQuotientMk_surjective hI)
    have hdim_Q : Module.finrank K (IdealQuotient hI) + 1 = Module.finrank K A := by
      have hq := Submodule.finrank_quotient_add_finrank (blockOneSquareSubmodule hr d k hm b)
      change Module.finrank K (IdealQuotient hI) +
        Module.finrank K ↥(blockOneSquareSubmodule hr d k hm b) = Module.finrank K A at hq
      rw [finrank_blockOneSquareSubmodule hr d k (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩) hm b] at hq
      exact hq
    have hsolvQ : IsSolvable K (IdealQuotient hI) := isSolvable_of_isNilpotent_blockQuot hnilQ
    have hI_le : blockOneSquareSubmodule hr d k hm b ≤ squareSubmodule K A :=
      blockOneSquareSubmodule_le_squareSubmodule hr d k hk1 hkd lam hm b C L hmat
        (hlam ⟨0, hr⟩).1
    have hsq_drop := finrank_squareSubmodule_idealQuotient_eq hr d k
      (hk1 ⟨0, hr⟩) (hkd ⟨0, hr⟩) hm b hI hI_le
    have hmaxSolvQ : HasMaxSolvabilityIndex K (IdealQuotient hI) :=
      (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvoQ hsolvQ (by omega)).mpr
        (by omega)
    exact ⟨hEvoQ, hnilQ,
      (hasMaxNilpotencyIndex_iff_hasMaxSolvabilityIndex_of_isNilpotent
        (by omega) hEvoQ hnilQ).mpr hmaxSolvQ⟩
  tfae_have 3 → 4 := h34
  tfae_have 3 → 1 := by
    intro h3
    have hmax := h34 h3
    have : FiniteDimensional K A := hfinA
    have hcodim_eq : Module.finrank K (squareSubmodule K A) = Module.finrank K A - 1 := by
      have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv (by omega)).mp hmax
      omega
    obtain ⟨hm, b, C, L, hb, hL_tri, hL_sub, hmat, hrk⟩ :=
      inSolvableBlockFamily_normalForm_of_codim hblk_nonnil hF' hcodim_eq
    have hcodim_b : Module.finrank K (squareSubmodule K A) = Module.finrank K A - 1 := by
      rw [← rank_structureMatrix_eq_finrank_squareSubmodule_block b hb, hrk]
    exact isDistributiveLattice_of_normalized_block_basis
      hchar hm b hb C L hL_tri hL_sub hmat hcodim_b
  tfae_finish

/-- **Theorem 6.3 normal form (`\label{th:clas_mod}`, "In this case...")**: if a finite-dimensional
evolution algebra `A` in `F(E₁, …, Eᵣ)` with non-nilpotent blocks has maximum index of
solvability, then `A` admits a natural basis `b` whose structure matrix has block lower-triangular
form `[[A_{2×2}, 0], [C, L]]` with `A = maxIndexTwoDimMatrix K`, `L` strictly lower triangular
with nonzero first subdiagonal, and `(structureMatrix b).rank = finrank K A - 1`. -/
theorem inSolvableBlockFamily_normalForm_of_hasMaxSolvabilityIndex
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hblk_nonnil : ∀ s, ∃ j : Fin (d s), j.val < k s ∧ lam s j ≠ 0)
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam)
    (hmax : HasMaxSolvabilityIndex K A) :
    ∃ (hm : 2 ≤ Module.finrank K A) (b : Module.Basis (Fin (Module.finrank K A)) K A)
      (C : Matrix (Fin (Module.finrank K A - 2)) (Fin 2) K)
      (L : Matrix (Fin (Module.finrank K A - 2)) (Fin (Module.finrank K A - 2)) K),
      IsNaturalBasis b ∧
      (∀ u v : Fin (Module.finrank K A - 2), u ≤ v → L u v = 0) ∧
      (∀ i : Fin (Module.finrank K A - 3),
        L ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≠ 0) ∧
      structureMatrix b =
        (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
          (0 : Matrix (Fin 2) (Fin (Module.finrank K A - 2)) K) C L).submatrix
          (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm ∧
      (structureMatrix b).rank = Module.finrank K A - 1 := by
  obtain ⟨n₀, hm₀, b₀, C₀, L₀, hb₀, hL₀, hmat₀⟩ := hF
  have hfinA : FiniteDimensional K A := Module.Finite.of_basis b₀
  have hF' : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam :=
    ⟨n₀, hm₀, b₀, C₀, L₀, hb₀, hL₀, hmat₀⟩
  have hsolv : IsSolvable K A := hF'.isSolvable
  have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b₀ hb₀
  have hfin_eq : Module.finrank K A = n₀ := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  have h1d : 1 ≤ Module.finrank K A := by
    have h1 := hk1 ⟨0, hr⟩
    have h2 := hkd ⟨0, hr⟩
    have h3 : d ⟨0, hr⟩ ≤ ∑ s : Fin r, d s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hcodim_eq : Module.finrank K (squareSubmodule K A) = Module.finrank K A - 1 := by
    have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv h1d).mp hmax
    omega
  exact inSolvableBlockFamily_normalForm_of_codim hblk_nonnil hF' hcodim_eq

/-- **Theorem 6.3 normal form (`\label{th:clas_mod}`, modular hypothesis)**: over a quadratically
closed field `K` (`ringChar K ≠ 2`), if a solvable non-nilpotent evolution algebra `A` in
`F(E₁, …, Eᵣ)` with non-nilpotent blocks has a modular subalgebra lattice, then it admits the
normal-form basis with structure matrix `[[[1, 1], [-1, -1]], 0; C, L]` of rank `dim A - 1`. -/
theorem inSolvableBlockFamily_normalForm_of_isModularLattice
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hchar : ringChar K ≠ 2) (hquad : ∀ a : K, ∃ b : K, b ^ 2 = a)
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hblk_nonnil : ∀ s, ∃ j : Fin (d s), j.val < k s ∧ lam s j ≠ 0)
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam)
    (hnonnil : ¬ IsNilpotent K A)
    (hmod : IsModularLattice (NonUnitalSubalgebra K A)) :
    ∃ (hm : 2 ≤ Module.finrank K A) (b : Module.Basis (Fin (Module.finrank K A)) K A)
      (C : Matrix (Fin (Module.finrank K A - 2)) (Fin 2) K)
      (L : Matrix (Fin (Module.finrank K A - 2)) (Fin (Module.finrank K A - 2)) K),
      IsNaturalBasis b ∧
      (∀ u v : Fin (Module.finrank K A - 2), u ≤ v → L u v = 0) ∧
      (∀ i : Fin (Module.finrank K A - 3),
        L ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≠ 0) ∧
      structureMatrix b =
        (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
          (0 : Matrix (Fin 2) (Fin (Module.finrank K A - 2)) K) C L).submatrix
          (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm ∧
      (structureMatrix b).rank = Module.finrank K A - 1 := by
  have htfae := (inSolvableBlockFamily_modularity_tfae
    hchar hquad hblk_nonnil hF hnonnil).out 2 4
  have hmax : HasMaxSolvabilityIndex K A := htfae.mp ⟨hmod, inferInstance⟩
  exact inSolvableBlockFamily_normalForm_of_hasMaxSolvabilityIndex hblk_nonnil hF hmax

end Theorem63

end Papers.arxiv_2502_05619
end
