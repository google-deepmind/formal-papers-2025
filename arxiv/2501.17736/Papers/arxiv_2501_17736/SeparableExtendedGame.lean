module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17736.UnentangledStrategies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separable Extended Non-Local Game Strategies

This module formalizes the separable-state extended non-local game formulation of Section 5 of
Schleppy and Soljanin (`arXiv:2501.17736v2`, *Winning Rates of $(n,k)$ Quantum Coset Monogamy
Games*):

1. **Separable tripartite states (`IsSeparableTripartiteState`)**:
   - Defines separability across the $A \mid BC$ cut as a finite convex combination
     $\rho = \sum_i p_i \, \rho_A^i \otimes \rho_{BC}^i$ of tensor products of density operators.
2. **Upper bound by deterministic unentangled strategies (`extendedGameWinProb_separable_le`)**:
   - Shows that for every separable tripartite state $\rho$ and local POVM families $B, C$,
     `extendedGameWinProb ρ B C ≤ optUnentangledWinProb n k`.
3. **Achievability and equality of optima (`exists_separable_extendedGameWinProb_eq`,
   `separableExtendedWinProbs`, `optSeparableExtendedWinProb`, `optSeparableExtendedWinProb_eq`)**:
   - Exhibits an explicit product state
     $\ket{\psi}\bra{\psi} \otimes (\ket{1 \otimes 1}\bra{1 \otimes 1})$ and local POVMs achieving
     `unentangledWinProbVal n k`, proving that the optimal winning probability over all separable
     tripartite extended-game strategies equals $p_{\mathrm{opt}}^u(n, k)$.

## Main declarations

- `Papers.arxiv_2501_17736.IsSeparableTripartiteState`,
  `Papers.arxiv_2501_17736.isSeparableTripartiteState_iff`: $A \mid BC$-separable tripartite
  states.
- `Papers.arxiv_2501_17736.extendedGameWinProb_separable_le`: upper bound
  $\mathrm{extendedGameWinProb}(\rho, B, C) \le p_{\mathrm{opt}}^u(n, k)$.
- `Papers.arxiv_2501_17736.exists_separable_extendedGameWinProb_eq`,
  `Papers.arxiv_2501_17736.separableExtendedWinProbs`,
  `Papers.arxiv_2501_17736.optSeparableExtendedWinProb`,
  `Papers.arxiv_2501_17736.optSeparableExtendedWinProb_eq`: equivalence between separable
  extended-game strategies and deterministic unentangled strategies.

## Source correspondence

- `Allerton2025.tex`:
  - Section 5: `IsSeparableTripartiteState`,
    `extendedGameWinProb_separable_le`, `exists_separable_extendedGameWinProb_eq`,
    `separableExtendedWinProbs`, `optSeparableExtendedWinProb`, `optSeparableExtendedWinProb_eq`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder Papers.arxiv_2501_17736

namespace Papers.arxiv_2501_17736

section SeparableExtendedGame

/-- A tripartite operator $\rho$ on $(\mathbb{C}^2)^{\otimes n} \otimes (\mathcal{H}_B \otimes
\mathcal{H}_C)$ is separable across the $A \mid BC$ cut if it is a finite convex combination
$\rho = \sum_{i} p_i \, \rho_A^i \otimes \rho_{BC}^i$ of tensor products of density operators. -/
def IsSeparableTripartiteState {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n : ℕ}
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ)
    (ρA : ι → (QubitVec n →L[ℂ] QubitVec n))
    (ρBC : ι → ((H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C))),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, IsDensityOp (ρA i)) ∧ (∀ i, IsDensityOp (ρBC i)) ∧
    ρ = ∑ i, (p i : ℂ) • TensorProduct.mapL (ρA i) (ρBC i)

theorem isSeparableTripartiteState_iff {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n : ℕ}
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))) :
    IsSeparableTripartiteState ρ ↔
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ)
        (ρA : ι → (QubitVec n →L[ℂ] QubitVec n))
        (ρBC : ι → ((H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C))),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, IsDensityOp (ρA i)) ∧ (∀ i, IsDensityOp (ρBC i)) ∧
        ρ = ∑ i, (p i : ℂ) • TensorProduct.mapL (ρA i) (ρBC i) :=
  Iff.rfl

private lemma sum_mapL_left {A B ι : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (s : Finset ι) (f : ι → (A →L[ℂ] A))
    (T : B →L[ℂ] B) :
    TensorProduct.mapL (∑ i ∈ s, f i) T = ∑ i ∈ s, TensorProduct.mapL (f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

private lemma extendedGameWinProb_tensor_le {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n)
    {σA : QubitVec n →L[ℂ] QubitVec n} (hσA : IsDensityOp σA)
    {σBC : (H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C)} (hσBC : IsDensityOp σBC)
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) :
    extendedGameWinProb (TensorProduct.mapL σA σBC) B C ≤ optUnentangledWinProb n k := by
  classical
  let _ := FiniteDimensional.completeSpace ℂ H_B
  let _ := FiniteDimensional.completeSpace ℂ H_C
  let _ := FiniteDimensional.completeSpace ℂ (H_B ⊗[ℂ] H_C)
  let _ := FiniteDimensional.completeSpace ℂ (QubitVec n)
  let q : BinSubspace n k → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℝ := fun W x z ↦
    (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
      (TensorProduct.mapL (B W x) (C W z) ∘L σBC).toLinearMap).re
  have hq_spec : ∀ W, ∀ x ∈ cosetReps W.submodule, ∀ z ∈ cosetReps (dualSubmodule W.submodule),
      0 ≤ q W x z ∧
        LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
          (TensorProduct.mapL (B W x) (C W z) ∘L σBC).toLinearMap = (q W x z : ℂ) := by
    intro W x hx z hz
    have htr := trace_comp_densityOp_of_nonneg hσBC
      (isPositive_mapL ((hB W).1 x hx) ((hC W).1 z hz))
    refine ⟨htr.2, ?_⟩
    apply Complex.ext
    · rfl
    · exact htr.1
  have hq_sum : ∀ W : BinSubspace n k,
      (∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule), q W x z) = 1 := by
    intro W
    have hinner : ∀ x,
        (∑ z ∈ cosetReps (dualSubmodule W.submodule), TensorProduct.mapL (B W x) (C W z)) =
          TensorProduct.mapL (B W x) (ContinuousLinearMap.id ℂ H_C) := fun x ↦ by
      rw [← (hC W).2]
      induction (cosetReps (dualSubmodule W.submodule)) using Finset.induction_on with
      | empty =>
        ext
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_right, ih]
    have hsum_op :
        (∑ x ∈ cosetReps W.submodule, ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          TensorProduct.mapL (B W x) (C W z)) =
          ContinuousLinearMap.id ℂ (H_B ⊗[ℂ] H_C) := by
      simp_rw [hinner]
      rw [← sum_mapL_left, (hB W).2, TensorProduct.mapL_id_id]
    have hsum_comp :
        (∑ x ∈ cosetReps W.submodule, ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          TensorProduct.mapL (B W x) (C W z) ∘L σBC) = σBC := by
      have h1 :
          (∑ x ∈ cosetReps W.submodule, ∑ z ∈ cosetReps (dualSubmodule W.submodule),
            TensorProduct.mapL (B W x) (C W z) ∘L σBC) =
            (∑ x ∈ cosetReps W.submodule, ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              TensorProduct.mapL (B W x) (C W z)) ∘L σBC := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, sum_apply]
      rw [h1, hsum_op, ContinuousLinearMap.id_comp]
    have htr := congrArg (fun T : (H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C) ↦
      (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C) T.toLinearMap).re) hsum_comp
    simpa [q, ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum, hσBC.2] using htr
  let M_op : QubitVec n →L[ℂ] QubitVec n :=
    (((qBinom 2 n k : ℕ) : ℝ)⁻¹ : ℂ) •
      ∑ W : BinSubspace n k,
        ∑ x ∈ cosetReps W.submodule,
          ∑ z ∈ cosetReps (dualSubmodule W.submodule),
            (q W x z : ℂ) •
              InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)
  have hwin_eq :
      extendedGameWinProb (TensorProduct.mapL σA σBC) B C =
        (LinearMap.trace ℂ (QubitVec n) (M_op ∘L σA).toLinearMap).re := by
    rw [extendedGameWinProb_def]
    have hterm : ∀ W, ∀ x ∈ cosetReps W.submodule, ∀ z ∈ cosetReps (dualSubmodule W.submodule),
        (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
          (TensorProduct.mapL
            (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
            (TensorProduct.mapL (B W x) (C W z)) ∘L TensorProduct.mapL σA σBC).toLinearMap).re =
          (LinearMap.trace ℂ (QubitVec n)
            (((q W x z : ℂ) •
              InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) ∘L
              σA).toLinearMap).re := by
      intro W x hx z hz
      rw [← TensorProduct.mapL_comp, trace_mapL, (hq_spec W x hx z hz).2, mul_comm,
        Complex.re_ofReal_mul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul,
        map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hsum_W :
        (∑ W : BinSubspace n k,
          ∑ x ∈ cosetReps W.submodule,
            ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                (TensorProduct.mapL
                  (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                  (TensorProduct.mapL (B W x) (C W z)) ∘L
                  TensorProduct.mapL σA σBC).toLinearMap).re) =
          (LinearMap.trace ℂ (QubitVec n)
            ((∑ W : BinSubspace n k,
              ∑ x ∈ cosetReps W.submodule,
                ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                  (q W x z : ℂ) •
                    InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) ∘L
              σA).toLinearMap).re := by
      have h1 :
          (∑ W : BinSubspace n k,
            ∑ x ∈ cosetReps W.submodule,
              ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                  (TensorProduct.mapL
                    (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                    (TensorProduct.mapL (B W x) (C W z)) ∘L
                    TensorProduct.mapL σA σBC).toLinearMap).re) =
            ∑ W : BinSubspace n k,
              ∑ x ∈ cosetReps W.submodule,
                ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                  (LinearMap.trace ℂ (QubitVec n)
                    (((q W x z : ℂ) •
                      InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) ∘L
                      σA).toLinearMap).re :=
        Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun x hx ↦
          Finset.sum_congr rfl fun z hz ↦ hterm W x hx z hz
      rw [h1]
      simp_rw [← Complex.re_sum, ← map_sum, ← ContinuousLinearMap.toLinearMap_sum]
      refine congrArg Complex.re (congrArg (LinearMap.trace ℂ (QubitVec n))
        (congrArg ContinuousLinearMap.toLinearMap ?_))
      ext v
      simp only [ContinuousLinearMap.comp_apply, sum_apply]
    rw [hsum_W]
    dsimp only [M_op]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  let Idx : BinSubspace n k → Type := fun W ↦
    ↥(cosetReps W.submodule) × ↥(cosetReps (dualSubmodule W.submodule))
  let Choice : Type := (W : BinSubspace n k) → Idx W
  let w : Choice → ℝ := fun α ↦ ∏ W : BinSubspace n k, q W (α W).1.1 (α W).2.1
  have hw_nonneg : ∀ α : Choice, 0 ≤ w α := fun α ↦
    Finset.prod_nonneg fun W _ ↦ (hq_spec W _ (α W).1.2 _ (α W).2.2).1
  have hw_sum : (∑ α : Choice, w α) = 1 := by
    rw [← Fintype.prod_sum (fun W (p : Idx W) ↦ q W p.1.1 p.2.1)]
    refine Finset.prod_eq_one fun W _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_coe_sort]
    rw [Finset.sum_coe_sort
      (f := fun x ↦ ∑ i ∈ cosetReps (dualSubmodule (Grassmannian.submodule W)), q W x i)]
    exact hq_sum W
  have hw_marg : ∀ (W₀ : BinSubspace n k) (p₀ : Idx W₀),
      (∑ α : Choice, if α W₀ = p₀ then w α else 0) = q W₀ p₀.1.1 p₀.2.1 := by
    intro W₀ p₀
    let H : (W : BinSubspace n k) → Idx W → ℝ := fun W p ↦
      if h : W = W₀ then (if p = h ▸ p₀ then q W p.1.1 p.2.1 else 0) else q W p.1.1 p.2.1
    have hα_eq : ∀ α : Choice, (if α W₀ = p₀ then w α else 0) = ∏ W, H W (α W) := by
      intro α
      split_ifs with hα
      · refine Finset.prod_congr rfl fun W _ ↦ ?_
        dsimp only [H]
        split_ifs with hW hinner
        · subst hW
          rfl
        · subst hW
          exact False.elim (hinner hα)
        · rfl
      · symm
        refine Finset.prod_eq_zero (Finset.mem_univ W₀) ?_
        simp [H, hα]
    simp_rw [hα_eq]
    rw [← Fintype.prod_sum H, Finset.prod_eq_single W₀]
    · simp only [H, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro W _ hW
      have hW_inner : (∑ p : Idx W, H W p) = ∑ p : Idx W, q W p.1.1 p.2.1 :=
        Finset.sum_congr rfl fun p _ ↦ by simp only [H, hW, ↓reduceDIte]
      rw [hW_inner, Fintype.sum_prod_type]
      simp only [Finset.sum_coe_sort]
      rw [Finset.sum_coe_sort
        (f := fun x ↦ ∑ i ∈ cosetReps (dualSubmodule (Grassmannian.submodule W)), q W x i)]
      exact hq_sum W
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ W₀))
  have hM_eq :
      M_op = ∑ α : Choice,
        (w α : ℂ) • unentangledStrategyOp (fun W ↦ (α W).1.1) (fun W ↦ (α W).2.1) := by
    have hW_op : ∀ W₀ : BinSubspace n k,
        (∑ x ∈ cosetReps W₀.submodule,
          ∑ z ∈ cosetReps (dualSubmodule W₀.submodule),
            (q W₀ x z : ℂ) •
              InnerProductSpace.rankOne ℂ (cosetState W₀ x z) (cosetState W₀ x z)) =
          ∑ α : Choice,
            (w α : ℂ) •
              InnerProductSpace.rankOne ℂ
                (cosetState W₀ (α W₀).1.1 (α W₀).2.1)
                (cosetState W₀ (α W₀).1.1 (α W₀).2.1) := by
      intro W₀
      rw [← Finset.sum_coe_sort (cosetReps W₀.submodule)]
      simp_rw [← Finset.sum_coe_sort (cosetReps (dualSubmodule W₀.submodule))]
      rw [← Fintype.sum_prod_type']
      have hsub :
          (∑ p₀ : Idx W₀,
            (q W₀ p₀.1.1 p₀.2.1 : ℂ) •
              InnerProductSpace.rankOne ℂ
                (cosetState W₀ p₀.1.1 p₀.2.1) (cosetState W₀ p₀.1.1 p₀.2.1)) =
            ∑ p₀ : Idx W₀,
              ∑ α : Choice,
                ((if α W₀ = p₀ then w α else 0 : ℝ) : ℂ) •
                  InnerProductSpace.rankOne ℂ
                    (cosetState W₀ p₀.1.1 p₀.2.1) (cosetState W₀ p₀.1.1 p₀.2.1) := by
        refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
        rw [← hw_marg W₀ p₀, Complex.ofReal_sum, Finset.sum_smul]
      rw [hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_eq_single (α W₀)]
      · simp
      · intro p₀ _ hp₀
        simp [hp₀.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ (α W₀)))
    dsimp only [M_op]
    simp_rw [hW_op, unentangledStrategyOp_def]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.smul_sum, smul_comm]
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Complex.ofReal_natCast]
    congr!
    push_cast
    rfl
  have hnorm_le : ‖M_op‖ ≤ optUnentangledWinProb n k := by
    rw [hM_eq]
    calc
      ‖∑ α : Choice,
          (w α : ℂ) • unentangledStrategyOp (fun W ↦ (α W).1.1) (fun W ↦ (α W).2.1)‖
          ≤ ∑ α : Choice,
              ‖(w α : ℂ) • unentangledStrategyOp (fun W ↦ (α W).1.1) (fun W ↦ (α W).2.1)‖ :=
            norm_sum_le _ _
      _ = ∑ α : Choice,
            w α * unentangledStrategyWinProb (fun W ↦ (α W).1.1) (fun W ↦ (α W).2.1) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg α),
              unentangledStrategyWinProb_def]
      _ ≤ ∑ α : Choice, w α * optUnentangledWinProb n k := by
            refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg α)
            rw [optUnentangledWinProb_eq hkn]
            exact unentangledStrategyWinProb_le hkn _ _
      _ = optUnentangledWinProb n k := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
  exact hwin_eq.trans_le ((trace_comp_densityOp_re_le_norm hσA M_op).trans hnorm_le)

/-- Every separable tripartite state $\rho = \sum_i p_i \rho_A^i \otimes \rho_{BC}^i$ and local
POVMs $B, C$ in the extended non-local Coset Monogamy Game achieve winning probability at most
$p_{\mathrm{opt}}^u(n, k)$. -/
theorem extendedGameWinProb_separable_le {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n)
    {ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))}
    (hρ : IsSeparableTripartiteState ρ)
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) :
    extendedGameWinProb ρ B C ≤ optUnentangledWinProb n k := by
  classical
  rcases hρ with ⟨ι, _, p, ρA, ρBC, hp_nonneg, hp_sum, hρA, hρBC, rfl⟩
  have hlin :
      extendedGameWinProb (∑ i : ι, (p i : ℂ) • TensorProduct.mapL (ρA i) (ρBC i)) B C =
        ∑ i : ι, p i * extendedGameWinProb (TensorProduct.mapL (ρA i) (ρBC i)) B C := by
    simp only [extendedGameWinProb_def]
    have hterm : ∀ W x z,
        (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
          (TensorProduct.mapL
            (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
            (TensorProduct.mapL (B W x) (C W z)) ∘L
            (∑ i : ι, (p i : ℂ) • TensorProduct.mapL (ρA i) (ρBC i))).toLinearMap).re =
          ∑ i : ι, p i *
            (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
              (TensorProduct.mapL
                (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                (TensorProduct.mapL (B W x) (C W z)) ∘L
                TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re := by
      intro W x z
      have hcomp :
          TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
              (TensorProduct.mapL (B W x) (C W z)) ∘L
            (∑ i : ι, (p i : ℂ) • TensorProduct.mapL (ρA i) (ρBC i)) =
            ∑ i : ι, (p i : ℂ) •
              (TensorProduct.mapL
                (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                (TensorProduct.mapL (B W x) (C W z)) ∘L
                TensorProduct.mapL (ρA i) (ρBC i)) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul]
      rw [hcomp, ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [hterm]
    have hswap1 :
        (∑ W : BinSubspace n k,
          ∑ x ∈ cosetReps W.submodule,
            ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              ∑ i : ι, p i *
                (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                  (TensorProduct.mapL
                    (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                    (TensorProduct.mapL (B W x) (C W z)) ∘L
                    TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re) =
          ∑ i : ι,
            ∑ W : BinSubspace n k,
              ∑ x ∈ cosetReps W.submodule,
                ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                  p i *
                    (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                      (TensorProduct.mapL
                        (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                        (TensorProduct.mapL (B W x) (C W z)) ∘L
                        TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re := by
      have hswap_inner : ∀ W : BinSubspace n k,
          (∑ x ∈ cosetReps W.submodule,
            ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              ∑ i : ι, p i *
                (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                  (TensorProduct.mapL
                    (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                    (TensorProduct.mapL (B W x) (C W z)) ∘L
                    TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re) =
            ∑ i : ι,
              ∑ x ∈ cosetReps W.submodule,
                ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                  p i *
                    (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                      (TensorProduct.mapL
                        (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                        (TensorProduct.mapL (B W x) (C W z)) ∘L
                        TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re := by
        intro W
        have h1 :
            (∑ x ∈ cosetReps W.submodule,
              ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                ∑ i : ι, p i *
                  (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                    (TensorProduct.mapL
                      (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                      (TensorProduct.mapL (B W x) (C W z)) ∘L
                      TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re) =
              ∑ x ∈ cosetReps W.submodule,
                ∑ i : ι,
                  ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                    p i *
                      (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                        (TensorProduct.mapL
                          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                          (TensorProduct.mapL (B W x) (C W z)) ∘L
                          TensorProduct.mapL (ρA i) (ρBC i)).toLinearMap).re :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        rw [h1, Finset.sum_comm]
      simp_rw [hswap_inner]
      exact Finset.sum_comm
    rw [hswap1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    ring
  rw [hlin]
  calc
    ∑ i : ι, p i * extendedGameWinProb (TensorProduct.mapL (ρA i) (ρBC i)) B C
        ≤ ∑ i : ι, p i * optUnentangledWinProb n k :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (extendedGameWinProb_tensor_le hkn (hρA i) (hρBC i) hB hC) (hp_nonneg i)
    _ = optUnentangledWinProb n k := by
          rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Achievability of `unentangledWinProbVal n k` by an explicit separable tripartite product state
and local POVMs in the extended non-local Coset Monogamy Game. -/
theorem exists_separable_extendedGameWinProb_eq {n k : ℕ} (hkn : k ≤ n) :
    ∃ (ρ : (QubitVec n ⊗[ℂ] (ℂ ⊗[ℂ] ℂ)) →L[ℂ] (QubitVec n ⊗[ℂ] (ℂ ⊗[ℂ] ℂ)))
      (B : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ))
      (C : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ)),
      IsSeparableTripartiteState ρ ∧
      (∀ W, IsPOVMOn (cosetReps W.submodule) (B W)) ∧
      (∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) ∧
      extendedGameWinProb ρ B C = unentangledWinProbVal n k := by
  classical
  obtain ⟨hφ_ne, heig⟩ := unentangledZeroEigenvec_spec hkn
  let φ := unentangledZeroEigenvec n k
  let ψ : QubitVec n := ((‖φ‖ : ℝ)⁻¹ : ℂ) • φ
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ_ne)]
  have hψ_inner : ⟪ψ, ψ⟫_ℂ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    simp [hψ_norm]
  let ρA : QubitVec n →L[ℂ] QubitVec n := InnerProductSpace.rankOne ℂ ψ ψ
  have hρA : IsDensityOp ρA := by
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self ψ), ?_⟩
    rw [InnerProductSpace.trace_rankOne, hψ_inner]
  let uBC : ℂ ⊗[ℂ] ℂ := (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
  have huBC_inner : ⟪uBC, uBC⟫_ℂ = 1 := by
    simp [uBC]
  let ρBC : (ℂ ⊗[ℂ] ℂ) →L[ℂ] (ℂ ⊗[ℂ] ℂ) := InnerProductSpace.rankOne ℂ uBC uBC
  have hρBC : IsDensityOp ρBC := by
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self uBC), ?_⟩
    rw [InnerProductSpace.trace_rankOne, huBC_inner]
  let ρ := TensorProduct.mapL ρA ρBC
  have hρ_sep : IsSeparableTripartiteState ρ :=
    ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ ρA, fun _ ↦ ρBC,
      fun _ ↦ zero_le_one, by simp, fun _ ↦ hρA, fun _ ↦ hρBC, by simp [ρ]⟩
  let x0 : BinSubspace n k → (Fin n → ZMod 2) := fun W ↦
    Classical.choose ((isCosetRepSet_cosetReps W.submodule) 0).exists
  let z0 : BinSubspace n k → (Fin n → ZMod 2) := fun W ↦
    Classical.choose ((isCosetRepSet_cosetReps (dualSubmodule W.submodule)) 0).exists
  have hx0_mem : ∀ W, x0 W ∈ cosetReps W.submodule := fun W ↦
    (Classical.choose_spec ((isCosetRepSet_cosetReps W.submodule) 0).exists).1
  have hz0_mem : ∀ W, z0 W ∈ cosetReps (dualSubmodule W.submodule) := fun W ↦
    (Classical.choose_spec ((isCosetRepSet_cosetReps (dualSubmodule W.submodule)) 0).exists).1
  have hx0_sub : ∀ W, x0 W ∈ W.submodule := fun W ↦ by
    have hq := (Classical.choose_spec ((isCosetRepSet_cosetReps W.submodule) 0).exists).2
    have hmem : x0 W - 0 ∈ W.submodule := by
      change x0 W - 0 ∈ W.submodule.toAddSubgroup
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact hq
    simpa using hmem
  have hz0_sub : ∀ W, z0 W ∈ dualSubmodule W.submodule := fun W ↦ by
    have hq :=
      (Classical.choose_spec ((isCosetRepSet_cosetReps (dualSubmodule W.submodule)) 0).exists).2
    have hmem : z0 W - 0 ∈ dualSubmodule W.submodule := by
      change z0 W - 0 ∈ (dualSubmodule W.submodule).toAddSubgroup
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact hq
    simpa using hmem
  let B : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ) := fun W x ↦
    if x = x0 W then ContinuousLinearMap.id ℂ ℂ else 0
  let C : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ) := fun W z ↦
    if z = z0 W then ContinuousLinearMap.id ℂ ℂ else 0
  have hB : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W) := fun W ↦ by
    refine ⟨fun x _ ↦ ?_, ?_⟩
    · dsimp only [B]
      split_ifs
      · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_id ℂ))
      · exact le_rfl
    · dsimp only [B]
      rw [Finset.sum_eq_single (x0 W)]
      · exact ite_eq_left rfl
      · intro x _ hx
        exact ite_eq_right hx
      · intro hmem
        exact False.elim (hmem (hx0_mem W))
  have hC : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W) := fun W ↦ by
    refine ⟨fun z _ ↦ ?_, ?_⟩
    · dsimp only [C]
      split_ifs
      · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_id ℂ))
      · exact le_rfl
    · dsimp only [C]
      rw [Finset.sum_eq_single (z0 W)]
      · exact ite_eq_left rfl
      · intro z _ hz
        exact ite_eq_right hz
      · intro hmem
        exact False.elim (hmem (hz0_mem W))
  refine ⟨ρ, B, C, hρ_sep, hB, hC, ?_⟩
  rw [extendedGameWinProb_def]
  have hW : ∀ W : BinSubspace n k,
      (∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (ℂ ⊗[ℂ] ℂ))
            (TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
              (TensorProduct.mapL (B W x) (C W z)) ∘L ρ).toLinearMap).re) =
        (⟪ψ, InnerProductSpace.rankOne ℂ (cosetState W 0 0) (cosetState W 0 0) ψ⟫_ℂ).re := by
    intro W
    rw [Finset.sum_eq_single (x0 W), Finset.sum_eq_single (z0 W)]
    · have hB0 : B W (x0 W) = ContinuousLinearMap.id ℂ ℂ := ite_eq_left rfl
      have hC0 : C W (z0 W) = ContinuousLinearMap.id ℂ ℂ := ite_eq_left rfl
      have hrank :
          InnerProductSpace.rankOne ℂ (cosetState W (x0 W) (z0 W))
              (cosetState W (x0 W) (z0 W)) =
            InnerProductSpace.rankOne ℂ (cosetState W 0 0) (cosetState W 0 0) := by
        have h := rankOne_cosetState_add_mem W 0 0 (hx0_sub W) (hz0_sub W)
        simpa using h
      rw [hB0, hC0, TensorProduct.mapL_id_id, hrank]
      dsimp only [ρ]
      rw [← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp, trace_mapL, hρBC.2, mul_one]
      dsimp only [ρA]
      rw [trace_comp_rankOne]
    · intro z _ hz
      have hCz : C W z = 0 := ite_eq_right hz
      rw [hCz, TensorProduct.mapL_zero_right, TensorProduct.mapL_zero_right,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero, map_zero,
        Complex.zero_re]
    · intro hmem
      exact False.elim (hmem (hz0_mem W))
    · intro x _ hx
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hBx : B W x = 0 := ite_eq_right hx
      rw [hBx, TensorProduct.mapL_zero_left, TensorProduct.mapL_zero_right,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero, map_zero,
        Complex.zero_re]
    · intro hmem
      exact False.elim (hmem (hx0_mem W))
  simp_rw [hW]
  have hsum_op :
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
          ∑ W : BinSubspace n k,
            (⟪ψ, InnerProductSpace.rankOne ℂ (cosetState W 0 0) (cosetState W 0 0) ψ⟫_ℂ).re =
        (⟪ψ, unentangledStrategyOp (fun _ : BinSubspace n k ↦ 0) (fun _ ↦ 0) ψ⟫_ℂ).re := by
    rw [unentangledStrategyOp_def, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_right, sum_apply, inner_sum]
    simp
  rw [hsum_op]
  have heig_ψ :
      unentangledStrategyOp (fun _ : BinSubspace n k ↦ 0) (fun _ ↦ 0) ψ =
        unentangledWinProbVal n k • ψ := by
    dsimp only [ψ]
    rw [map_smul, heig, smul_comm]
  rw [heig_ψ, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, hψ_inner]
  simp

/-- The set of winning probabilities achievable by separable tripartite states and local POVMs in
the extended non-local Coset Monogamy Game. -/
def separableExtendedWinProbs (n k : ℕ) : Set ℝ :=
  {p : ℝ | ∃ (H_B H_C : Type)
    (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : FiniteDimensional ℂ H_B)
    (_ : NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : FiniteDimensional ℂ H_C)
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)),
    IsSeparableTripartiteState ρ ∧
    (∀ W, IsPOVMOn (cosetReps W.submodule) (B W)) ∧
    (∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) ∧
    extendedGameWinProb ρ B C = p}

theorem mem_separableExtendedWinProbs_iff (n k : ℕ) (p : ℝ) :
    p ∈ separableExtendedWinProbs n k ↔
      ∃ (H_B H_C : Type)
        (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : FiniteDimensional ℂ H_B)
        (_ : NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : FiniteDimensional ℂ H_C)
        (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
        (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
        (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)),
        IsSeparableTripartiteState ρ ∧
        (∀ W, IsPOVMOn (cosetReps W.submodule) (B W)) ∧
        (∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) ∧
        extendedGameWinProb ρ B C = p :=
  Iff.rfl

/-- Optimal winning probability over all separable tripartite states and POVMs in the extended
non-local Coset Monogamy Game. -/
noncomputable def optSeparableExtendedWinProb (n k : ℕ) : ℝ :=
  sSup (separableExtendedWinProbs n k)

theorem optSeparableExtendedWinProb_def (n k : ℕ) :
    optSeparableExtendedWinProb n k = sSup (separableExtendedWinProbs n k) :=
  rfl

/-- Equivalence between the separable extended-game optimum and the deterministic unentangled
optimum $p_{\mathrm{opt}}^u(n, k)$. -/
theorem optSeparableExtendedWinProb_eq {n k : ℕ} (hkn : k ≤ n) :
    optSeparableExtendedWinProb n k = optUnentangledWinProb n k := by
  obtain ⟨ρ, B, C, hρ, hB, hC, heq⟩ := exists_separable_extendedGameWinProb_eq hkn
  have hmem : unentangledWinProbVal n k ∈ separableExtendedWinProbs n k :=
    ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ρ, B, C, hρ, hB, hC, heq⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨unentangledWinProbVal n k, hmem⟩ ?_
    rintro p ⟨H_B, H_C, _, _, _, _, _, _, ρ', B', C', hρ', hB', hC', rfl⟩
    exact extendedGameWinProb_separable_le hkn hρ' hB' hC'
  · have hbdd : BddAbove (separableExtendedWinProbs n k) := by
      refine ⟨optUnentangledWinProb n k, ?_⟩
      rintro p ⟨H_B, H_C, _, _, _, _, _, _, ρ', B', C', hρ', hB', hC', rfl⟩
      exact extendedGameWinProb_separable_le hkn hρ' hB' hC'
    rw [optUnentangledWinProb_eq hkn]
    exact le_csSup hbdd hmem

end SeparableExtendedGame

end Papers.arxiv_2501_17736
